import Target

-- Lift the cycle to the integer line. Each entry of a path product carries
-- a winding number k, counting 7 to 0 positively and 0 to 7 negatively.
abbrev Node := Fin 8
abbrev Mat8 := Matrix Node Node ℝ

def wires8 : List Node := [0,3,6,4,1,7,2,0,5,3,6,4,1,7,2,0,5,3,6,4,1,7,2,0,5,3,6,4]
def dest8 : Node → Node := ![0,2,3,4,5,6,1,7]

def next8 (e : Node) : Node := e+1
theorem diff8 (e : Node) : e ≠ next8 e := by revert e; decide
def wind8 (i j : Node) : ℤ :=
  if i=0 ∧ j=7 then 1 else if i=7 ∧ j=0 then -1 else 0

def allow8 (e i j : Node) : Prop := i=j ∨ (i=next8 e ∧ j=e) ∨ (i=e ∧ j=next8 e)
def pos8 (i : Node) (k : ℤ) : ℤ := i.val + 8*k

def loStep8 (l : ℤ) (e : Node) := if (l-1)%8 = e.val then l-1 else l
def hiStep8 (u : ℤ) (e : Node) := if u%8 = e.val then u+1 else u
def lo8 (l : List Node) (j : Node) : ℤ := l.foldl loStep8 j.val
def hi8 (l : List Node) (j : Node) : ℤ := l.foldl hiStep8 j.val

theorem local8 (e i j : Node) (h : allow8 e i j) (k : ℤ) :
    let x := pos8 j k
    let y := pos8 i (k+wind8 i j)
    y = x ∨ (y = x+1 ∧ x%8 = e.val) ∨ (y = x-1 ∧ (x-1)%8 = e.val) := by
  have hp : ∀ a b c : Node, (b=c ∨ (b=next8 a ∧ c=a) ∨ (b=a ∧ c=next8 a)) →
      ((b.val : ℤ) + 8*wind8 b c = c.val ∨
      ((b.val : ℤ) + 8*wind8 b c = (c.val:ℤ)+1 ∧ c.val = a.val) ∨
      ((b.val : ℤ) + 8*wind8 b c = (c.val:ℤ)-1 ∧ ((c.val:ℤ)-1)%8 = a.val)) := by decide
  have g := hp e i j h
  simp only [pos8]
  omega

theorem bound_step8 (l : List Node) (e i j b : Node) (k : ℤ) (h : allow8 e i j)
    (g : lo8 l b ≤ pos8 j k ∧ pos8 j k ≤ hi8 l b) :
    lo8 (l++[e]) b ≤ pos8 i (k+wind8 i j) ∧ pos8 i (k+wind8 i j) ≤ hi8 (l++[e]) b := by
  change lo8 l b ≤ _ ∧ _ ≤ hi8 l b at g
  have f := local8 e i j h k
  simp only [lo8,hi8,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
  have step (x y a b : ℤ) (g : a ≤ x ∧ x ≤ b)
      (h : y=x ∨ (y=x+1 ∧ x%8=e.val) ∨ (y=x-1 ∧ (x-1)%8=e.val)) :
      loStep8 a e ≤ y ∧ y ≤ hiStep8 b e := by
    unfold loStep8 hiStep8
    split_ifs <;> omega
  exact step _ _ _ _ g f

theorem bound_last8 (j : Node) (k : ℤ)
    (h : lo8 wires8 j ≤ pos8 (dest8 j) k ∧ pos8 (dest8 j) k ≤ hi8 wires8 j) :
    (k=0 ∨ k=1) ∧ (j=6 → k=1) := by
  have h0 : ∀ i : Node, (dest8 i).val < lo8 wires8 i + 8 ∧
      hi8 wires8 i < (dest8 i).val + 16 ∧ (i=6 → (dest8 i).val < lo8 wires8 i) := by decide +kernel
  have g := h0 j
  unfold pos8 at h
  exact ⟨by omega, fun e => by have v := g.2.2 e; omega⟩

def sgn8 (k : ℤ) : ℝ := if k%2=0 then 1 else -1
theorem sgn8_add (a b : ℤ) : sgn8 (a+b) = sgn8 a * sgn8 b := by
  unfold sgn8
  split_ifs <;> norm_num <;> omega

def carried8 (l : List Node) (X Y D : Mat8) : Prop :=
  ∀ i j (a b c : ℝ), (∀ k : ℤ, lo8 l j ≤ pos8 i k ∧ pos8 i k ≤ hi8 l j →
    a + b * sgn8 k + c * k = 0) → a * X i j + b * Y i j + c * D i j = 0

theorem carried_start8 : carried8 [] 1 1 0 := by
  intro i j a b c h
  by_cases e : i=j
  · subst i
    simpa [sgn8] using h 0 (by simp [lo8,hi8,pos8])
  simp [e]

def twist8 (R : Mat8) : Mat8 := Matrix.of fun i j => sgn8 (wind8 i j) * R i j
def rate8 (R : Mat8) : Mat8 := Matrix.of fun i j => (wind8 i j : ℝ) * R i j

theorem carried_next8 {l : List Node} {X Y D : Mat8} (h : carried8 l X Y D)
    (e : Node) (R : Mat8) (g : ∀ i j, R i j ≠ 0 → allow8 e i j) :
    carried8 (l++[e]) (R*X) (twist8 R*Y) (R*D+rate8 R*X) := by
  intro i b a u c p
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.mul_sum, mul_add,
    ← Finset.sum_add_distrib,twist8,rate8,Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases z : R i j = 0
  · simp [z]
  have t := h j b (a+c*(wind8 i j : ℝ)) (u*sgn8 (wind8 i j)) c (by
    intro k hk
    have v := p _ (bound_step8 l e i j b k (g i j z) hk)
    rw [sgn8_add, Int.cast_add] at v
    linear_combination v)
  linear_combination R i j * t

-- X sums path amplitudes, Y changes their sign at each crossing, and D
-- weights them by k. The trace pairing of X with D stays zero. At the
-- proposed permutation all columns contribute nonnegatively and column 6
-- contributes one, independently of the signs of the permutation.
def Good8 (l : List Node) (X : Mat8) : Prop :=
  ∃ Y D : Mat8, X.transpose * X = 1 ∧ Y.transpose * Y = 1 ∧
    carried8 l X Y D ∧ Matrix.trace (X.transpose * D) = 0

theorem good_start8 : Good8 [] 1 :=
  ⟨1, 0, by simp, by simp, carried_start8, by simp⟩

theorem flux8 (R : Mat8) (h : R 0 7 ^ 2 = R 7 0 ^ 2) :
    Matrix.trace (R.transpose * rate8 R) = 0 := by
  have w (i j : Node) :
      R i j * rate8 R i j = (if j=7 then if i=0 then R 0 7 ^ 2 else 0 else 0) -
        (if j=0 then if i=7 then R 7 0 ^ 2 else 0 else 0) := by
    simp only [rate8,Matrix.of_apply,wind8]
    by_cases a : j = 0 <;> by_cases b : j = 7 <;>
      by_cases c : i = 0 <;> by_cases d : i = 7 <;>
      simp_all [sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    w, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_irrel,h]

theorem good_step8 {l : List Node} {X : Mat8} (hx : Good8 l X)
    (e : Node) (R : Mat8) (g : ∀ i j, R i j ≠ 0 → allow8 e i j)
    (r : R.transpose * R = 1) (t : (twist8 R).transpose * twist8 R = 1)
    (f : R 0 7 ^ 2 = R 7 0 ^ 2) :
    Good8 (l++[e]) (R*X) := by
  obtain ⟨Y,D,h,k,c,z⟩ := hx
  refine ⟨_,_,?_,?_,carried_next8 c e R g,?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose, r, one_mul,h]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (twist8 R), t, one_mul,k]
  rw [Matrix.transpose_mul, mul_add, Matrix.trace_add, Matrix.mul_assoc,
    ← Matrix.mul_assoc R.transpose R, r, one_mul,z,zero_add,
    Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose, Matrix.trace_mul_comm,
    Matrix.mul_assoc, mul_eq_one_comm.mp h, mul_one]
  exact flux8 R f

theorem impossible8 {X : Mat8} (hx : Good8 wires8 X)
    (hp : ∀ i j, i ≠ dest8 j → X i j = 0) : False := by
  obtain ⟨Y,D,h,k,c,z⟩ := hx
  have unitX (j : Node) : X (dest8 j) j ^ 2 = 1 := by
    have t := congrArg (fun M : Mat8 => M j j) h
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at t
    rw [Finset.sum_eq_single (dest8 j) (fun i _ hi => by rw [hp i j hi, zero_mul])
      (by simp)] at t
    exact (sq _).trans t
  have unitY (j : Node) : Y (dest8 j) j ^ 2 ≤ 1 := by
    have t := congrArg (fun M : Mat8 => M j j) k
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,← sq] at t
    rw [← t]
    exact Finset.single_le_sum (f := fun i => Y i j ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  have pos (j : Node) : 0 ≤ X (dest8 j) j * D (dest8 j) j := by
    have u := c (dest8 j) j 1 (-1) (-2) (by
      intro w hw
      rcases (bound_last8 j w hw).1 with rfl | rfl <;> norm_num [sgn8])
    have v := congrArg (fun x => X (dest8 j) j * x) u
    nlinarith only [v,unitX j,unitY j,sq_nonneg (X (dest8 j) j-Y (dest8 j) j)]
  have t := c (dest8 6) 6 1 0 (-1) (by
    intro w hw
    rw [(bound_last8 6 w hw).2 rfl]
    simp)
  have td : D (dest8 6) 6 = X (dest8 6) 6 := by linarith
  have col (j : Node) : (X.transpose * D) j j = X (dest8 j) j * D (dest8 j) j := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact Finset.sum_eq_single (dest8 j) (fun i _ hi => by rw [hp i j hi, zero_mul]) (by simp)
  simp only [Matrix.trace, Matrix.diag_apply, col] at z
  have a := Finset.single_le_sum (f := fun j => X (dest8 j) j * D (dest8 j) j)
    (fun j _ => pos j) (Finset.mem_univ (6 : Node))
  rw [z,td,← sq,unitX] at a
  norm_num at a

-- P acts by a signed bit flip. The eight matrices B form a basis of the
-- subspace on which paired left and right actions give plane rotations.
abbrev Bits8 := Fin 3 → Bool
abbrev Phys8 := Matrix Bits8 Bits8 ℝ

def bit8 (i : Node) : Bits8 :=
  ![i.val.testBit 0, i.val.testBit 1, i.val.testBit 2]

theorem allbit8 (x : Bits8) : ∃ j, x = bit8 j := by
  have t : ∀ a b c : Bool, ∃ j, ![a,b,c] = bit8 j := by decide
  have h : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  obtain ⟨j,hj⟩ := t (x 0) (x 1) (x 2)
  exact ⟨j,h.trans hj⟩

def flip8 (a : Node) (x : Bits8) : Bits8 := fun i => bit8 a i ^^ x i
def dot8 (a : Node) (x : Bits8) : Bool :=
  ((bit8 a 0 && x 0) ^^ (bit8 a 1 && x 1)) ^^ (bit8 a 2 && x 2)

def eps8 (v : Bool) : ℝ := if v then -1 else 1
theorem eps_mul8 (a b : Bool) : eps8 (a ^^ b) = eps8 a * eps8 b := by
  cases a <;> cases b <;> norm_num [eps8]
theorem eps_sq8 (a : Bool) : eps8 a ^ 2 = 1 := by cases a <;> norm_num [eps8]
theorem eps_ne8 (a : Bool) : eps8 a ≠ 0 := by cases a <;> norm_num [eps8]

def mark8 (f : Bits8 → Bits8) (s : Bits8 → Bool) : Phys8 :=
  Matrix.of fun i j => if i=f j then eps8 (s j) else 0

theorem mark_mul8 (f g : Bits8 → Bits8) (s t : Bits8 → Bool) (i j : Bits8) :
    (mark8 f s * mark8 g t) i j =
      if i=f (g j) then eps8 (s (g j) ^^ t j) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (g j)]
  · simp [mark8,eps_mul8,ite_mul]
  · intro k _ hk
    simp [mark8,hk]
  · simp

def pf8 (e : Node) := flip8 (![1,2,4,2,1,2,4,2] e)
def ps8 (e : Node) := dot8 (![1,3,6,2,3,6,4,7] e)
def bf8 (i : Node) := flip8 (![0,1,3,7,5,4,6,2] i)
def bs8 (i : Node) (x : Bits8) :=
  (![false,false,true,false,true,false,true,false] i) ^^
    dot8 (![0,1,2,4,6,5,3,7] i) x
def P8 (e : Node) := mark8 (pf8 e) (ps8 e)
def B8 (i : Node) := mark8 (bf8 i) (bs8 i)

theorem Bzero8 : B8 0 = 1 := by
  ext i j
  obtain ⟨n,rfl⟩ := allbit8 j
  have h : ∀ n : Node, bf8 0 (bit8 n) = bit8 n ∧ bs8 0 (bit8 n) = false := by decide
  simp [B8,mark8,(h n).1,(h n).2,eps8,Matrix.one_apply]

theorem Pacts8 (e : Node) (x : Bits8) :
    pf8 e (pf8 e x) = x ∧ ps8 e (pf8 e x) = !ps8 e x := by
  obtain ⟨n,rfl⟩ := allbit8 x
  revert e n
  decide +kernel

theorem Psquare8 (e : Node) : P8 e * P8 e = -1 := by
  ext i j
  rw [P8,mark_mul8,(Pacts8 e j).1,(Pacts8 e j).2]
  by_cases hij : i=j <;> cases ps8 e j <;> simp [eps8,hij]

theorem Ptrans8 (e : Node) : (P8 e).transpose = -P8 e := by
  ext i j
  have h : j = pf8 e i ↔ i = pf8 e j := by
    constructor <;> rintro rfl <;> exact (Pacts8 e _).1.symm
  simp only [P8,mark8,Matrix.transpose_apply,Matrix.of_apply, Matrix.neg_apply,h]
  by_cases u : i = pf8 e j
  · subst i
    rw [(Pacts8 e j).2]
    cases ps8 e j <;> simp [eps8]
  simp [u]

def rev8 (e : Node) : Bool := decide (e = 7)
def anti8 (e : Node) : Bool := decide (e = 0 ∨ e = 7)
def hit8 (e i : Node) : Bool := decide (i=e ∨ i=next8 e)

theorem Pfront8 (e : Node) : P8 e * B8 e = eps8 (rev8 e) • B8 (next8 e) := by
  have h : ∀ e n : Node, pf8 e (bf8 e (bit8 n)) = bf8 (next8 e) (bit8 n) ∧
      (ps8 e (bf8 e (bit8 n)) ^^ bs8 e (bit8 n)) =
      (rev8 e ^^ bs8 (next8 e) (bit8 n)) := by decide +kernel
  ext i j
  obtain ⟨n,rfl⟩ := allbit8 j
  rw [P8,B8,mark_mul8,(h e n).1,(h e n).2]
  simp [B8,mark8,eps_mul8,mul_ite]

theorem Pback8 (e : Node) : P8 e * B8 (next8 e) = -eps8 (rev8 e) • B8 e := by
  have h := congrArg (fun M : Phys8 => P8 e * M) (Pfront8 e)
  change P8 e * (P8 e * B8 e) = P8 e * (eps8 (rev8 e) • B8 (next8 e)) at h
  rw [← mul_assoc,Psquare8,neg_one_mul,mul_smul_comm] at h
  rw [neg_smul, ← smul_neg, h, smul_smul,← sq,eps_sq8,one_smul]

theorem comm8 (e i : Node) :
    B8 i * P8 e = eps8 (anti8 e ^^ hit8 e i) • (P8 e * B8 i) := by
  have h : ∀ e i n : Node,
      bf8 i (pf8 e (bit8 n)) = pf8 e (bf8 i (bit8 n)) ∧
      (bs8 i (pf8 e (bit8 n)) ^^ ps8 e (bit8 n)) =
      ((anti8 e ^^ hit8 e i) ^^ (ps8 e (bf8 i (bit8 n)) ^^ bs8 i (bit8 n))) := by
    decide +kernel
  ext a b
  obtain ⟨n,rfl⟩ := allbit8 b
  rw [B8,P8,Matrix.smul_apply,mark_mul8,mark_mul8,(h e i n).1,(h e i n).2]
  simp [eps_mul8,mul_ite,mul_assoc]

-- Actions compose in opposite orders on the two sides. For identity left
-- action the right factor is scalar, by comparing two input strings for
-- each nonidentity flip. Thus the induced action is diagonal.
def Rel8 (Q S : Phys8) (R : Mat8) : Prop :=
  ∀ i, Q * B8 i * S = ∑ j, R j i • B8 j

theorem rel_id8 : Rel8 1 1 1 := by
  intro i
  simp [Matrix.one_apply,ite_smul]

theorem rel_comp8 {Q S A T : Phys8} {R W : Mat8}
    (u : Rel8 Q S R) (v : Rel8 A T W) : Rel8 (A*Q) (S*T) (W*R) := by
  intro i
  unfold Rel8 at v
  rw [← mul_assoc _ S T, mul_assoc A Q, mul_assoc A _ S, u]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,v,
    Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem inject8 (x : Bits8) : Function.Injective (fun i => bf8 i x) := by
  obtain ⟨n,rfl⟩ := allbit8 x
  have h : ∀ n i j : Node, bf8 i (bit8 n) = bf8 j (bit8 n) → i=j := by decide +kernel
  exact fun _ _ => h n _ _

theorem entry8 {S : Phys8} {R : Mat8} (h : Rel8 1 S R)
    (i k : Node) (x : Bits8) :
    (B8 i * S) (bf8 k x) x = R k i * eps8 (bs8 k x) := by
  have t := h i
  rw [one_mul] at t
  rw [t,Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [B8,mark8]
  · intro j _ hj
    have u : bf8 k x ≠ bf8 j x := fun he => hj (inject8 x he.symm)
    simp [B8,mark8,u]
  · simp

theorem pair8 {S : Phys8} {R : Mat8} (h : Rel8 1 S R)
    (i j k : Node) (x : Bits8) (p : bf8 i (bf8 k x) = bf8 j x) :
    R j i = R k 0 * eps8 ((bs8 i (bf8 k x) ^^ bs8 k x) ^^ bs8 j x) := by
  have a := entry8 h 0 k x
  rw [Bzero8,one_mul] at a
  have b := entry8 h i j x
  rw [← p, Matrix.mul_apply, Finset.sum_eq_single (bf8 k x)] at b
  · rw [a] at b
    have c : B8 i (bf8 i (bf8 k x)) (bf8 k x) = eps8 (bs8 i (bf8 k x)) := by
      simp [B8,mark8]
    rw [c] at b
    rw [eps_mul8,eps_mul8]
    apply mul_right_cancel₀ (eps_ne8 (bs8 j x))
    rw [← b,mul_assoc (R k 0) _ _,mul_assoc _ (eps8 (bs8 j x)),← sq,eps_sq8]
    ring
  · intro y _ hy
    have f : bf8 i (bf8 k x) ≠ bf8 i y := by
      have inj (i : Node) (z : Bits8) : bf8 i (bf8 i z) = z := by
        obtain ⟨n,rfl⟩ := allbit8 z
        revert i n
        decide +kernel
      intro e
      apply hy
      rw [← inj i y,← e,inj]
    simp [B8,mark8,f]
  · simp

theorem diag8 {S : Phys8} {R : Mat8} (h : Rel8 1 S R) (j i : Node) (hne : j ≠ i) :
    R j i = 0 := by
  have van (k : Node) (hk : k ≠ 0) : R k 0 = 0 := by
    let u : Node → Node := ![0,2,1,1,1,1,1,1]
    let v : Node → Node := ![0,7,7,6,5,4,3,2]
    let y : Node → Bits8 := fun k => bit8 (![0,4,4,2,2,2,2,4] k)
    let sign : Node → Bits8 → Bool := fun k x =>
      (bs8 (u k) (bf8 k x) ^^ bs8 k x) ^^ bs8 (v k) x
    have chk : ∀ n : Node, n ≠ 0 →
        bf8 (u n) (bf8 n (bit8 0)) = bf8 (v n) (bit8 0) ∧
        bf8 (u n) (bf8 n (y n)) = bf8 (v n) (y n) ∧
        sign n (bit8 0) ≠ sign n (y n) := by
      unfold sign y v u
      decide +kernel
    obtain ⟨a,b,c⟩ := chk k hk
    have eq : R k 0 * eps8 (sign k (bit8 0)) = R k 0 * eps8 (sign k (y k)) :=
      (pair8 h _ _ _ _ a).symm.trans (pair8 h _ _ _ _ b)
    have inj : Function.Injective eps8 := by
      intro r s
      cases r <;> cases s <;> norm_num [eps8]
    by_contra ne
    exact c (inj (mul_left_cancel₀ ne eq))
  have eq : S = R 0 0 • (1 : Phys8) := by
    have a := h 0
    rw [Bzero8,one_mul,one_mul,Finset.sum_eq_single 0
      (fun k _ hk => by rw [van k hk,zero_smul]) (by simp),Bzero8] at a
    exact a
  have g := entry8 h i j (bit8 0)
  have n : bf8 j (bit8 0) ≠ bf8 i (bit8 0) := fun e => hne (inject8 _ e)
  rw [eq,mul_smul_comm,mul_one] at g
  simp [B8,mark8,n,eps_ne8] at g
  exact g

-- Plane rotations on cyclically adjacent coordinates.
def G8 (e : Node) (a b : ℝ) : Mat8 := Matrix.of fun j i =>
  if i=e then (if j=e then a else 0) + (if j=next8 e then b else 0)
  else if i=next8 e then (if j=next8 e then a else 0) - (if j=e then b else 0)
  else if j=i then 1 else 0

theorem column8 {M : Type} [AddCommGroup M] [Module ℝ M]
    (e : Node) (a b : ℝ) (f : Node → M) (i : Node) :
    ∑ j, G8 e a b j i • f j =
    if i=e then a • f e + b • f (next8 e)
    else if i=next8 e then a • f (next8 e) - b • f e
    else f i := by
  by_cases h : i=e
  · simp [G8,h,add_smul,ite_smul,Finset.sum_add_distrib]
  by_cases k : i=next8 e
  · simp [G8,k,(diff8 e).symm,sub_smul,ite_smul,Finset.sum_sub_distrib]
  simp [G8,h,k,ite_smul]

theorem orthG8 (e : Node) (a b : ℝ) (h : a^2+b^2=1) :
    (G8 e a b).transpose * G8 e a b = 1 := by
  ext i j
  have t := column8 e a b (fun k => G8 e a b k j) i
  simp only [smul_eq_mul] at t
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [t,Matrix.one_apply]
  have n := diff8 e
  by_cases r : i=e
  · subst i
    by_cases s : j=e
    · subst j
      simpa [G8,n,n.symm,sq] using h
    by_cases u : j=next8 e
    · subst j
      simp [G8,n,n.symm]
      ring
    simp [G8,s,u,Ne.symm s,Ne.symm u]
  by_cases w : i=next8 e
  · subst i
    by_cases s : j=e
    · subst j
      simp [G8,n,n.symm,mul_comm]
    by_cases u : j=next8 e
    · subst j
      simpa [G8,n,n.symm,sq] using h
    simp [G8,s,u,Ne.symm s,Ne.symm u]
  by_cases s : j=e
  · subst j
    simp [G8,r,w]
  by_cases u : j=next8 e
  · subst j
    simp [G8,r,w,n.symm]
  simp [G8,r,w,s,u]

theorem twistG8 (e : Node) (a b : ℝ) :
    twist8 (G8 e a b) = G8 e a (eps8 (rev8 e)*b) := by
  have diag (i : Node) : sgn8 (wind8 i i) = 1 := by
    fin_cases i <;> rfl
  have off (i : Node) : sgn8 (wind8 (next8 i) i) = eps8 (rev8 i) ∧
      sgn8 (wind8 i (next8 i)) = eps8 (rev8 i) := by
    fin_cases i <;> exact ⟨rfl,rfl⟩
  ext i j
  have n := diff8 e
  by_cases p : j=e
  · subst j
    by_cases r : i=e
    · subst i
      simp [twist8,G8,diag,n]
    by_cases s : i=next8 e
    · subst i
      simp [twist8,G8,(off e).1,n.symm]
    simp [twist8,G8,r,s]
  by_cases q : j=next8 e
  · subst j
    by_cases r : i=e
    · subst i
      simp [twist8,G8,(off e).2,n,n.symm]
    by_cases s : i=next8 e
    · subst i
      simp [twist8,G8,diag,n.symm]
    simp [twist8,G8,r,s,p]
  by_cases r : i=j
  · subst i
    simp [twist8,G8,p,q,diag]
  simp [twist8,G8,p,q,r]

theorem goodG8 {l : List Node} {X : Mat8} (hx : Good8 l X)
    (e : Node) (a b : ℝ) (h : a^2+b^2=1) : Good8 (l++[e]) (G8 e a b * X) := by
  apply good_step8 hx e _ _ (orthG8 e a b h)
  · rw [twistG8]
    apply orthG8
    rw [mul_pow,eps_sq8,one_mul,h]
  · fin_cases e <;> norm_num [G8,next8,Fin.add_def]
  · intro i j hij
    by_cases n : i=j
    · exact Or.inl n
    by_cases p : j=e
    · subst j
      by_cases t : i=next8 e
      · exact Or.inr (Or.inl ⟨t,rfl⟩)
      simp [G8,n,t] at hij
    by_cases q : j=next8 e
    · subst j
      by_cases t : i=e
      · exact Or.inr (Or.inr ⟨t,rfl⟩)
      simp [G8,n,t,p] at hij
    simp [G8,n,p,q] at hij

-- A physical rotation with coefficients c and t acts on the B matrices
-- by a double angle rotation when paired with the indicated right factor.
def Q8 (e : Node) (c t : ℝ) : Phys8 := c • (1 : Phys8) + t • P8 e

theorem multQ8 (e : Node) (c t d u : ℝ) :
    Q8 e c t * Q8 e d u = Q8 e (c*d-t*u) (c*u+t*d) := by
  simp only [Q8,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    Psquare8]
  module

theorem unitQ8 (e : Node) (c t : ℝ) (h : c^2+t^2=1) :
    (Q8 e c t).transpose * Q8 e c t = 1 := by
  have a : (Q8 e c t).transpose = Q8 e c (-t) := by
    simp [Q8,Ptrans8]
  rw [a,multQ8,show c*c- -t*t=1 by nlinarith, show c*t+ -t*c=0 by ring]
  simp [Q8]

theorem detQ8 (e : Node) (x : ℝ) : (Q8 e (Real.cos x) (Real.sin x)).det = 1 := by
  let U := Q8 e (Real.cos (x/2)) (Real.sin (x/2))
  have a : U.transpose * U = 1 := unitQ8 _ _ _ (Real.cos_sq_add_sin_sq _)
  have b : U * U = Q8 e (Real.cos x) (Real.sin x) := by
    unfold U
    rw [multQ8]
    congr 1
    · have t := Real.cos_two_mul' (x/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
      simpa [sq] using t.symm
    · have t := Real.sin_two_mul (x/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
      rw [t]
      ring
  rw [← b,Matrix.det_mul]
  have t := congrArg Matrix.det a
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at t
  exact t

theorem expand8 (e i : Node) (c t u : ℝ) :
    Q8 e c t * B8 i * Q8 e c u =
    (c*c-t*(u*eps8 (anti8 e ^^ hit8 e i))) • B8 i +
      (c*(u*eps8 (anti8 e ^^ hit8 e i))+t*c) • (P8 e * B8 i) := by
  have p : P8 e * B8 i * P8 e = -eps8 (anti8 e ^^ hit8 e i) • B8 i := by
    rw [mul_assoc,comm8,mul_smul_comm,← mul_assoc,Psquare8,neg_one_mul,smul_neg,neg_smul]
  simp only [Q8,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    p,comm8]
  module

theorem relQ8 (e : Node) (c t : ℝ) (h : c^2+t^2=1) :
    Rel8 (Q8 e c t) (Q8 e c (-t * eps8 (anti8 e)))
      (G8 e (c^2-t^2) (2*c*t*eps8 (rev8 e))) := by
  intro i
  rw [column8,expand8,eps_mul8]
  have a (b : Bool) : -t * eps8 (anti8 e) * (eps8 (anti8 e)*eps8 b) = -t*eps8 b := by
    rw [← mul_assoc,mul_assoc (-t),← sq,eps_sq8,mul_one]
  rw [a]
  have n := diff8 e
  have m : c*t+t*c = 2*c*t := by ring
  have z : c*c-t*t = c^2-t^2 := by ring
  by_cases p : i=e
  · subst i
    rw [Pfront8]
    simp [hit8,show eps8 true = -1 by rfl,z,m,smul_smul]
  by_cases q : i=next8 e
  · subst i
    rw [Pback8]
    simp [hit8,show eps8 true = -1 by rfl,z,m,n.symm,smul_smul,sub_eq_add_neg]
  have w : c*c+t*t=1 := by nlinarith
  simp [hit8,p,q,show eps8 false = 1 by rfl,w,mul_comm c t]

theorem lift8 {l : List Node} {Q S : Phys8} {R : Mat8} (v : Rel8 Q S R)
    (g : Good8 l R) (e : Node) (c t : ℝ) (h : c^2+t^2=1) :
    ∃ T W, Rel8 (Q8 e c t * Q) T W ∧ Good8 (l++[e]) W := by
  refine ⟨_,_,rel_comp8 v (relQ8 e c t h),goodG8 g _ _ _ ?_⟩
  rw [mul_pow _ (eps8 _), eps_sq8, mul_one]
  linear_combination (c^2+t^2+1)*h

-- Five quarter turns in the auxiliary space impose the forbidden support.
-- Undoing them reduces the support claim to the identity action above.
noncomputable def turn8 (e : Node) := Q8 e (Real.cos (Real.pi/4)) (Real.sin (Real.pi/4))
noncomputable def witness8 (l : List Node) : Phys8 := (l.map turn8).prod
def swap8 (e i : Node) := if i=e then next8 e else if i=next8 e then e else i
def perm8 (l : List Node) (j : Node) := l.foldr swap8 j

theorem witSO8 (l : List Node) : (witness8 l).transpose * witness8 l = 1 ∧
    (witness8 l).det = 1 := by
  induction l with
  | nil => simp [witness8]
  | cons e l ih =>
    change (turn8 e * witness8 l).transpose * (turn8 e * witness8 l) = 1 ∧
      (turn8 e * witness8 l).det = 1
    have a : (turn8 e).transpose * turn8 e = 1 := unitQ8 _ _ _ (Real.cos_sq_add_sin_sq _)
    rw [Matrix.transpose_mul,mul_assoc,← mul_assoc (turn8 e).transpose,a,one_mul,
      ih.1,Matrix.det_mul,ih.2,mul_one,turn8,detQ8]
    exact ⟨rfl,rfl⟩

theorem undo8 (e : Node) :
    ∃ T, Rel8 (turn8 e).transpose T (G8 e 0 (-eps8 (rev8 e))) := by
  let c := Real.cos (Real.pi/4)
  have u : Real.sin (Real.pi/4) = c := by
    unfold c
    rw [Real.sin_pi_div_four,Real.cos_pi_div_four]
  have h := Real.cos_sq_add_sin_sq (Real.pi/4)
  rw [u] at h
  change c^2+c^2=1 at h
  have t : (turn8 e).transpose = Q8 e c (-c) := by
    simp [turn8,Q8,Ptrans8,u,c,Real.cos_pi_div_four]
  have v := relQ8 e c (-c) (by nlinarith)
  rw [show c^2-(-c)^2=0 by ring,show 2*c*(-c) = -1 by nlinarith, neg_one_mul] at v
  rw [t]
  exact ⟨_,v⟩

theorem pull8 (e i j : Node) (X : Mat8)
    (h : (G8 e 0 (-eps8 (rev8 e)) * X) (swap8 e i) j = 0) : X i j = 0 := by
  have n := diff8 e
  have g (k : Node) (a : ℝ)
      (p : ∀ m, G8 e 0 (-eps8 (rev8 e)) k m = if m=i then a else 0)
      (z : a ≠ 0) (w : k = swap8 e i) : X i j = 0 := by
    rw [← w,Matrix.mul_apply] at h
    simp [p,ite_mul,z] at h
    exact h
  by_cases p : i=e
  · subst i
    apply g (next8 e) (-eps8 (rev8 e)) _ (neg_ne_zero.mpr (eps_ne8 _)) (by simp [swap8])
    intro m
    by_cases r : m=e <;> by_cases s : m=next8 e <;> simp [G8,r,s,n.symm,Ne.symm]
  by_cases q : i=next8 e
  · subst i
    apply g e (eps8 (rev8 e)) _ (eps_ne8 _) (by simp [swap8,p])
    intro m
    by_cases r : m=e <;> by_cases s : m=next8 e <;> simp [G8,r,s,n,n.symm,Ne.symm]
  apply g i 1 _ one_ne_zero (by simp [swap8,p,q])
  intro m
  by_cases r : m=e
  · subst m
    simp [G8,q,Ne.symm p]
  by_cases s : m=next8 e
  · subst m
    simp [G8,p,n.symm,Ne.symm q]
  simp only [G8,Matrix.of_apply,ite_eq_right r,ite_eq_right s,eq_comm (a := i)]

theorem witSupport8 (l : List Node) {S : Phys8} {R : Mat8} (h : Rel8 (witness8 l) S R)
    (i j : Node) (hne : i ≠ perm8 l j) : R i j = 0 := by
  induction l generalizing S R i with
  | nil =>
    rw [show witness8 [] = 1 by rfl] at h
    exact diag8 h _ _ hne
  | cons e l ih =>
    obtain ⟨T,t⟩ := undo8 e
    have a := rel_comp8 h t
    have u : (turn8 e).transpose * turn8 e = 1 := unitQ8 _ _ _ (Real.cos_sq_add_sin_sq _)
    rw [show witness8 (e::l) = turn8 e * witness8 l by rfl,← mul_assoc,u,one_mul] at a
    apply pull8 e i j R
    apply ih a
    have inv : ∀ e i : Node, swap8 e (swap8 e i) = i := by decide
    intro eq
    exact hne ((inv e i).symm.trans (congrArg (swap8 e) eq))

def chosen8 : List Node := [1,2,3,4,5]

theorem contradiction8 {S : Phys8} {R : Mat8} (h : Rel8 (witness8 chosen8) S R)
    (g : Good8 wires8 R) : False := by
  have p : ∀ j : Node, perm8 chosen8 j = dest8 j := by decide
  exact impossible8 g fun i j n => witSupport8 _ h i j (by rwa [p])

-- Move all controlled signs to the left and track the two parities.
-- The next physical rotation then selects one of the eight generators.
abbrev Flags8 := Bool × Bool

def phase8 (p : Flags8) (x : Bits8) : Bool :=
  (p.1 && x 0 && x 1) ^^ (p.2 && x 1 && x 2)
def C8 (p : Flags8) : Phys8 := Matrix.diagonal fun x => eps8 (phase8 p x)

def edge8 (p : Flags8) (w : Fin 3) : Node :=
  if w=0 then if p.1 then 4 else 0
  else if w=2 then if p.2 then 2 else 6
  else if p.1 then if p.2 then 7 else 1
  else if p.2 then 5 else 3

noncomputable def rot8 (w : Fin 3) (a : ℝ) : Phys8 := by
  classical
  exact fun i j =>
    if ∀ k : Fin 3, k ≠ w → i k = j k then
      if i w = j w then Real.cos (a / 2)
      else if j w = true then -Real.sin (a / 2) else Real.sin (a / 2)
    else 0

def cz8 (u v : Fin 3) : Phys8 := by
  classical
  exact fun i j =>
    if i = j then if j u = true ∧ j v = true then -1 else 1 else 0

theorem hitRot8 (p : Flags8) (w : Fin 3) (x : Bits8) :
    (∀ k : Fin 3, pf8 (edge8 p w) x k = if k=w then !x k else x k) ∧
    (x w ^^ phase8 p x) = (phase8 p (pf8 (edge8 p w) x) ^^ ps8 (edge8 p w) x) := by
  obtain ⟨n,rfl⟩ := allbit8 x
  revert p w n
  decide +kernel

theorem rotate8 (p : Flags8) (w : Fin 3) (a : ℝ) :
    rot8 w a * C8 p = C8 p * Q8 (edge8 p w) (Real.cos (a/2)) (Real.sin (a/2)) := by
  ext i j
  rw [C8,Matrix.mul_diagonal,Matrix.diagonal_mul]
  obtain ⟨f,s⟩ := hitRot8 p w j
  have ff : pf8 (edge8 p w) j w ≠ j w := by rw [f]; simp
  simp only [rot8,Q8,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,P8,mark8,
    Matrix.of_apply,Matrix.one_apply]
  by_cases u : ∀ k : Fin 3, k ≠ w → i k = j k
  · rw [ite_eq_left u]
    by_cases v : i w = j w
    · have t : i=j := by
        funext k
        by_cases g : k=w
        · rwa [g]
        exact u k g
      have n : j ≠ pf8 (edge8 p w) j := fun g => ff (congrFun g.symm w)
      subst i
      simp [n,mul_comm]
    have t : i = pf8 (edge8 p w) j := by
      funext k
      rw [f]
      by_cases g : k=w
      · subst k
        simp only [ite_true]
        revert v
        cases i w <;> cases j w <;> decide
      simpa [g] using u k g
    have n : i ≠ j := fun g => v (congrFun g w)
    have d := congrArg eps8 s
    rw [eps_mul8,eps_mul8] at d
    rw [ite_eq_right v,ite_eq_right n,ite_eq_left t,t]
    cases q : j w <;>
      simp [q,show eps8 false=1 by rfl,show eps8 true= -1 by rfl] at d ⊢ <;>
      linear_combination Real.sin (a/2) * d
  have n : i ≠ j := by rintro rfl; exact u (by simp)
  have t : i ≠ pf8 (edge8 p w) j := by
    rintro rfl
    exact u fun k hk => by rw [f,ite_eq_right hk]
  simp [u,n,t]

def toggle8 (p : Flags8) (w : Fin 3) : Flags8 :=
  if w=0 then (!p.1,p.2) else (p.1,!p.2)

theorem toggleCZ8 (p : Flags8) (u v : Fin 3) (h : (u=0 ∧ v=1) ∨ (u=1 ∧ v=2)) :
    cz8 u v * C8 p = C8 (toggle8 p u) := by
  ext i j
  rw [C8,C8,Matrix.mul_diagonal,Matrix.diagonal_apply]
  have t : ((j u && j v) ^^ phase8 p j) = phase8 (toggle8 p u) j := by
    obtain ⟨n,rfl⟩ := allbit8 j
    revert p u v n
    decide +kernel
  by_cases d : i=j
  · subst i
    rw [← t,eps_mul8]
    simp [cz8,eps8]
  simp [cz8,d]

theorem initC8 : C8 (false,false) = 1 := by
  ext i j
  simp [C8,phase8,Matrix.diagonal_apply,Matrix.one_apply,eps8]

theorem unitC8 (p : Flags8) : (C8 p).transpose * C8 p = 1 := by
  rw [C8,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
  simp [← sq,eps_sq8]

theorem detC8 : (C8 (true,false)).det = 1 := by
  let s : Finset Bits8 := {bit8 3,bit8 7}
  have h : ∀ x : Bits8, phase8 (true,false) x = true ↔ x ∈ s := by
    intro x
    obtain ⟨n,rfl⟩ := allbit8 x
    unfold s
    revert n
    decide +kernel
  rw [C8,Matrix.det_diagonal,← Finset.prod_subset (Finset.subset_univ s)
    (by intro x _ hx; simp [eps8,h,hx])]
  have n : bit8 3 ≠ bit8 7 := by decide
  have a : phase8 (true,false) (bit8 3) = true := by decide
  have b : phase8 (true,false) (bit8 7) = true := by decide
  simp [s,n,a,b,eps8]

-- Follow the exact gate fold of the three-wire conjunct, including the
-- remaining controlled sign and the final rotation on wire zero.
abbrev Gate8 := Sum (Fin 3) (Fin 3 × Fin 3)
abbrev State8 := Phys8 × List ℝ
abbrev Hist8 := Flags8 × List Node

noncomputable def exec8 (s : State8) (g : Gate8) : State8 :=
  match g with
  | .inl w => (rot8 w (s.2.headD 0) * s.1, s.2.drop 1)
  | .inr (u,v) => (cz8 u v * s.1, s.2)

def advance8 (s : Hist8) (g : Gate8) : Hist8 :=
  match g with
  | .inl w => (s.1,s.2++[edge8 s.1 w])
  | .inr (u,_) => (toggle8 s.1 u,s.2)

def valid8 (g : Gate8) : Bool :=
  match g with
  | .inl _ => true
  | .inr (u,v) => decide ((u=0 ∧ v=1) ∨ (u=1 ∧ v=2))

def tracks8 (s : State8) (a : Hist8) : Prop :=
  ∃ Q S R, s.1 = C8 a.1 * Q ∧ Rel8 Q S R ∧ Good8 a.2 R

theorem tracks_step8 {s : State8} {a : Hist8} (h : tracks8 s a) (g : Gate8)
    (z : valid8 g = true) : tracks8 (exec8 s g) (advance8 a g) := by
  obtain ⟨Q,S,R,p,r,k⟩ := h
  cases g with
  | inl w =>
    obtain ⟨T,W,u,v⟩ := lift8 r k (edge8 a.1 w) _ _
      (Real.cos_sq_add_sin_sq (s.2.headD 0 / 2))
    refine ⟨_,T,W,?_,u,v⟩
    simp only [exec8,advance8,p,← mul_assoc,rotate8]
  | inr pair =>
    obtain ⟨i,j⟩ := pair
    simp only [valid8,decide_eq_true_eq] at z
    refine ⟨Q,S,R,?_,r,k⟩
    simp only [exec8,advance8,p,← mul_assoc,toggleCZ8 _ _ _ z]

theorem tracks_run8 (l : List Gate8) (z : l.all valid8 = true)
    {s : State8} {a : Hist8} (h : tracks8 s a) :
    tracks8 (l.foldl exec8 s) (l.foldl advance8 a) := by
  induction l generalizing s a with
  | nil => exact h
  | cons g l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at z
    exact ih z.2 (tracks_step8 h g z.1)

def program8 : List Gate8 :=
  let initial : List Gate8 := (List.finRange 3).map Sum.inl
  let pairs : List (Fin 3 × Fin 3) := [(0,1),(1,2)]
  let layer : List Gate8 := pairs.flatMap fun pair => [.inr pair,.inl pair.1,.inl pair.2]
  initial ++ (List.replicate 6 layer).flatten ++ [.inr (0,1),.inl 0]

noncomputable def target8 := C8 (true,false) * witness8 chosen8

theorem misses8 (angles : List ℝ) : (program8.foldl exec8 (1,angles)).1 ≠ target8 := by
  have g : tracks8 (1,angles) ((false,false),[]) :=
    ⟨1,1,1,by simp [initC8],rel_id8,good_start8⟩
  have h := tracks_run8 program8 (by decide +kernel) g
  have order : program8.foldl advance8 ((false,false),[]) = ((true,false),wires8) := by
    decide +kernel
  rw [order] at h
  obtain ⟨Q,S,R,p,r,k⟩ := h
  intro he
  have u : C8 (true,false) * Q = C8 (true,false) * witness8 chosen8 := p.symm.trans he
  have t := congrArg (fun M => (C8 (true,false)).transpose * M) u
  simp only [← mul_assoc,unitC8,one_mul] at t
  rw [t] at r
  exact contradiction8 r k

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have u : target8.transpose * target8 = 1 := by
    rw [target8,Matrix.transpose_mul,mul_assoc,← mul_assoc (C8 _).transpose,
      unitC8,one_mul,(witSO8 chosen8).1]
  have d : target8.det = 1 := by
    rw [target8,Matrix.det_mul,detC8,(witSO8 chosen8).2,mul_one]
  obtain ⟨angles,_,r⟩ := h.1 target8 u d
  exact misses8 angles r
