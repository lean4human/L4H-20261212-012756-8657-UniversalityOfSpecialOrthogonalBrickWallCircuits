import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let rotation (n : ℕ) (wire : Fin n) (angle : ℝ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
    fun row col =>
      if ∀ other : Fin n, other ≠ wire → row other = col other then
        if row wire = col wire then Real.cos (angle / 2)
        else if col wire = true then -Real.sin (angle / 2) else Real.sin (angle / 2)
      else 0
  let controlledZ (n : ℕ) (first second : Fin n) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
    fun row col =>
      if row = col then
        if col first = true ∧ col second = true then -1 else 1
      else 0
  let reachesEveryTarget (n repetitions parameterCount : ℕ)
      (layerPairs : List (Fin n × Fin n))
      (remainder : List (Sum (Fin n) (Fin n × Fin n))) : Prop :=
    let initial : List (Sum (Fin n) (Fin n × Fin n)) :=
      (List.finRange n).map Sum.inl
    let layer : List (Sum (Fin n) (Fin n × Fin n)) :=
      layerPairs.flatMap fun pair => [.inr pair, .inl pair.1, .inl pair.2]
    let gates := initial ++ (List.replicate repetitions layer).flatten ++ remainder
    ∀ target : Matrix (Fin n → Bool) (Fin n → Bool) ℝ,
      target.transpose * target = 1 →
      target.det = 1 →
      ∃ angles : List ℝ, angles.length = parameterCount ∧
        (gates.foldl
          (fun (state : Matrix (Fin n → Bool) (Fin n → Bool) ℝ × List ℝ) gate =>
            match gate with
            | .inl wire =>
              (rotation n wire (state.2.headD 0) * state.1, state.2.drop 1)
            | .inr (first, second) =>
              (controlledZ n first second * state.1, state.2))
          (1, angles)).1 = target
  exact
    reachesEveryTarget 3 6 28 [(0, 1), (1, 2)]
      [.inr (0, 1), .inl 0] ∧
    reachesEveryTarget 4 19 120 [(0, 1), (2, 3), (1, 2)]
      [.inr (0, 1), .inl 0, .inl 1] ∧
    reachesEveryTarget 5 61 496 [(0, 1), (2, 3), (1, 2), (3, 4)]
      [.inr (0, 1), .inl 0, .inl 1, .inr (2, 3), .inl 2]
