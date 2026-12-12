-- Prove2me | solution 1 for IsingLTL.BeliefProp.theorem_3_2_ghs
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:53:00.873082+00:00
-- url     : https://prove2.me/submissions/d32dc222-f64f-457e-bafa-fa55cfe64bd9

import Definitions.hex_16.hex_86.Def_IsingLTL_BeliefProp_IsingModel

open scoped BigOperators
open Filter IsingLTL.BeliefProp

noncomputable section

namespace IsingGHS

private abbrev Quad (α : Type*) := α × α × α × α
private abbrev Replica (V : Type*) := V → Quad Bool

private def rotate (q : Quad Bool) : Fin 4 → ℝ :=
  let a := spin q.1
  let b := spin q.2.1
  let c := spin q.2.2.1
  let d := spin q.2.2.2
  ![(a + b + c + d) / 2, (a + b - c - d) / 2,
    (a - b + c - d) / 2, (-a + b + c - d) / 2]

private theorem rotate_inner (p q : Quad Bool) :
    (∑ r, rotate p r * rotate q r) =
      spin p.1 * spin q.1 + spin p.2.1 * spin q.2.1 +
      spin p.2.2.1 * spin q.2.2.1 + spin p.2.2.2 * spin q.2.2.2 := by
  simp [Fin.sum_univ_four, rotate]
  ring

private theorem two_axis_nonneg (n : ℕ) : 0 ≤ (2 : ℝ) ^ n + (-2 : ℝ) ^ n := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_pow]
    positivity
  · rw [ho.neg_pow, add_neg_cancel]

private theorem sign_factor_nonneg (m n : ℕ) : 0 ≤ 1 + (-1 : ℝ) ^ m * (-1) ^ n := by
  rw [← pow_add]
  rcases Nat.even_or_odd (m + n) with he | ho
  · rw [he.neg_pow, one_pow]
    norm_num
  · rw [ho.neg_pow, one_pow]
    norm_num

/-- The rotated spin vectors are the eight signed coordinate vectors of length two
and the eight sign vectors whose coordinate product is one. -/
private theorem local_moment_nonneg (n : Fin 4 → ℕ) :
    0 ≤ ∑ q : Quad Bool, ∏ r, rotate q r ^ n r := by
  have hsum : (∑ q : Quad Bool, ∏ r, rotate q r ^ n r) =
      ((2 : ℝ) ^ n 0 + (-2) ^ n 0) * 0 ^ n 1 * 0 ^ n 2 * 0 ^ n 3 +
      0 ^ n 0 * ((2 : ℝ) ^ n 1 + (-2) ^ n 1) * 0 ^ n 2 * 0 ^ n 3 +
      0 ^ n 0 * 0 ^ n 1 * ((2 : ℝ) ^ n 2 + (-2) ^ n 2) * 0 ^ n 3 +
      0 ^ n 0 * 0 ^ n 1 * 0 ^ n 2 * ((2 : ℝ) ^ n 3 + (-2) ^ n 3) +
      (1 + (-1 : ℝ) ^ n 0 * (-1) ^ n 3) *
        (1 + (-1 : ℝ) ^ n 1 * (-1) ^ n 3) *
        (1 + (-1 : ℝ) ^ n 2 * (-1) ^ n 3) := by
    simp [Quad, Fintype.sum_prod_type, Fin.prod_univ_four, rotate, spin]
    norm_num
    -- The last factor of each sign vector is the product of the first three.
    have sq : (-1 : ℝ) ^ n 3 * (-1) ^ n 3 = 1 := by
      rw [← mul_pow]
      norm_num
    ring_nf at sq ⊢
    have cube : (-1 : ℝ) ^ (n 3 * 3) = (-1 : ℝ) ^ n 3 := by
      rw [show n 3 * 3 = n 3 * 2 + n 3 by omega, pow_add, sq, one_mul]
    rw [sq, cube]
    ring
  rw [hsum]
  have ha := two_axis_nonneg (n 0)
  have hb := two_axis_nonneg (n 1)
  have hc := two_axis_nonneg (n 2)
  have hd := two_axis_nonneg (n 3)
  have h0 := sign_factor_nonneg (n 0) (n 3)
  have h1 := sign_factor_nonneg (n 1) (n 3)
  have h2 := sign_factor_nonneg (n 2) (n 3)
  positivity

section Cone

variable {V : Type*} [Fintype V] [DecidableEq V]

private def moment (a : V × Fin 4 → ℕ) (z : Replica V) : ℝ :=
  ∏ i, rotate (z i.1) i.2 ^ a i

private def NonnegMoments (f : Replica V → ℝ) : Prop :=
  ∀ a : V × Fin 4 → ℕ, 0 ≤ ∑ z, f z * moment a z

private def Multiplier (f : Replica V → ℝ) : Prop :=
  ∀ g : Replica V → ℝ, NonnegMoments g → NonnegMoments (fun z => f z * g z)

private theorem moments_one : NonnegMoments (fun _ : Replica V => 1) := by
  classical
  intro a
  simp only [one_mul, moment, Fintype.prod_prod_type]
  rw [← Fintype.prod_sum (fun i (q : Quad Bool) => ∏ r, rotate q r ^ a (i, r))]
  exact Finset.prod_nonneg fun i _ => local_moment_nonneg (fun r => a (i, r))

private theorem multiplier_const (c : ℝ) (hc : 0 ≤ c) :
    Multiplier (fun _ : Replica V => c) := by
  intro g hg a
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg hc (hg a)

private theorem multiplier_add {f g : Replica V → ℝ} (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun z => f z + g z) := by
  intro h hh a
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hf h hh a) (hg h hh a)

private theorem multiplier_mul {f g : Replica V → ℝ} (hf : Multiplier f) (hg : Multiplier g) :
    Multiplier (fun z => f z * g z) := by
  intro h hh a
  simpa only [mul_assoc] using hf (fun z => g z * h z) (hg h hh) a

private theorem multiplier_scale {f : Replica V → ℝ} (hf : Multiplier f) {c : ℝ}
    (hc : 0 ≤ c) : Multiplier (fun z => c * f z) :=
  multiplier_mul (multiplier_const c hc) hf

private theorem multiplier_sum {I : Type*} {s : Finset I} {f : I → Replica V → ℝ}
    (hf : ∀ i ∈ s, Multiplier (f i)) : Multiplier (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using multiplier_const (V := V) 0 le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact multiplier_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem multiplier_pow {f : Replica V → ℝ} (hf : Multiplier f) (n : ℕ) :
    Multiplier (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using multiplier_const (V := V) 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using multiplier_mul ih hf

private theorem multiplier_exp {f : Replica V → ℝ} (hf : Multiplier f) :
    Multiplier (fun z => Real.exp (f z)) := by
  intro g hg a
  have hterm (z : Replica V) :
      Tendsto (fun n => (∑ k ∈ Finset.range n, f z ^ k / (k.factorial : ℝ)) * g z * moment a z)
        atTop (nhds (Real.exp (f z) * g z * moment a z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (f z)).tendsto_sum_nat.mul_const _ |>.mul_const _
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ fun z _ => hterm z) ?_
  exact Eventually.of_forall fun n =>
    multiplier_sum (s := Finset.range n) (f := fun k z => f z ^ k / (k.factorial : ℝ))
      (fun k _ => by
        simpa only [div_eq_mul_inv, mul_comm] using
          multiplier_scale (multiplier_pow hf k) (c := (k.factorial : ℝ)⁻¹) (by positivity))
      g hg a

private theorem multiplier_trace {f : Replica V → ℝ} (hf : Multiplier f) : 0 ≤ ∑ z, f z := by
  simpa [moment] using hf (fun _ => 1) moments_one (fun _ => 0)

private theorem multiplier_rotate (i : V) (r : Fin 4) :
    Multiplier (fun z : Replica V => rotate (z i) r) := by
  classical
  intro g hg a
  let p : V × Fin 4 := (i, r)
  refine (hg (Function.update a p (a p + 1))).trans_eq ?_
  apply Finset.sum_congr rfl
  intro z _
  have h (b : V × Fin 4 → ℕ) :
      moment (Function.update b p (b p + 1)) z = rotate (z i) r * moment b z := by
    let f : V × Fin 4 → ℝ := fun j => rotate (z j.1) j.2 ^ b j
    calc
      _ = ∏ j, Function.update f p (rotate (z i) r * f p) j := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = p
        · subst j
          simp [p, f, pow_succ, mul_comm]
        · simp [hj, f]
      _ = _ := by
        rw [Finset.prod_update_of_mem (Finset.mem_univ p), mul_assoc,
          Finset.sdiff_singleton_eq_erase, Finset.mul_prod_erase _ f (Finset.mem_univ p)]
        rfl
  rw [h]
  change g z * (rotate (z i) r * moment a z) = (rotate (z i) r * g z) * moment a z
  ring

end Cone

section FiniteModel

variable {V : Type*} [Fintype V] [DecidableEq V]

private def energy (J : V → V → ℝ) (B : V → ℝ) (x : V → Bool) : ℝ :=
  (∑ u, ∑ v, J u v * (spin (x u) * spin (x v))) + ∑ u, B u * spin (x u)

private def tally (J : V → V → ℝ) (B : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  ∑ x, Real.exp (energy J B x) * f x

private def mean (J : V → V → ℝ) (B : V → ℝ) (f : (V → Bool) → ℝ) : ℝ :=
  tally J B f / tally J B (fun _ => 1)

private theorem partition_pos (J : V → V → ℝ) (B : V → ℝ) :
    0 < tally J B (fun _ => 1) := by
  classical
  exact Finset.sum_pos (fun x _ => by positivity) ⟨fun _ => true, Finset.mem_univ _⟩

private def shift (B : V → ℝ) (k : V) (t : ℝ) : V → ℝ :=
  B + t • Pi.single k 1

private def site (j : V) (x : V → Bool) : ℝ := spin (x j)

private theorem energy_shift (J : V → V → ℝ) (B : V → ℝ) (k : V) (t : ℝ) (x : V → Bool) :
    energy J (shift B k t) x = energy J B x + t * site k x := by
  simp only [energy, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have h : (∑ u, t * Pi.single (M := fun _ : V => ℝ) k (1 : ℝ) u * spin (x u)) = t * site k x := by
    rw [Finset.sum_eq_single k]
    · simp [site]
    · intro u _ huk
      simp [Pi.single_eq_of_ne huk]
    · simp
  rw [h, add_assoc]

private theorem mean_shift_deriv (J : V → V → ℝ) (B : V → ℝ) (k : V) (f : (V → Bool) → ℝ) :
    HasDerivAt (fun t => mean J (shift B k t) f)
      (mean J B (f * site k) - mean J B f * mean J B (site k)) 0 := by
  have hT (g : (V → Bool) → ℝ) :
      HasDerivAt (fun t => tally J (shift B k t) g) (tally J B (g * site k)) 0 := by
    unfold tally
    apply HasDerivAt.fun_sum
    intro x _
    simp only [energy_shift]
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (site k x)).const_add (energy J B x)
    simpa only [id_eq, one_mul, zero_mul, add_zero, Pi.mul_apply, mul_comm, mul_left_comm] using
      h.exp.mul_const (g x)
  have hz : tally J B (fun _ => 1) ≠ 0 := (partition_pos J B).ne'
  have hs : shift B k 0 = B := by ext u; simp [shift]
  have h := (hT f).div (hT (fun _ => 1)) (by simpa only [hs] using hz)
  have hone : (fun _ : V → Bool => (1 : ℝ)) * site k = site k := by
    funext x
    exact one_mul (site k x)
  rw [hs, hone] at h
  have hquot : (tally J B (f * site k) * tally J B (fun _ => 1) -
      tally J B f * tally J B (site k)) / tally J B (fun _ => 1) ^ 2 =
      mean J B (f * site k) - mean J B f * mean J B (site k) := by
    simp only [mean]
    field_simp
  rw [hquot] at h
  exact h

private def thirdCumulant (J : V → V → ℝ) (B : V → ℝ) (j k l : V) : ℝ :=
  mean J B (site j * site k * site l) - mean J B (site j * site k) * mean J B (site l) -
    mean J B (site j * site l) * mean J B (site k) - mean J B (site k * site l) * mean J B (site j) +
    2 * mean J B (site j) * mean J B (site k) * mean J B (site l)

private theorem mixed_eq_cumulant (J : V → V → ℝ) (B : V → ℝ) (j k l : V) :
    partialDeriv l (partialDeriv k (fun H => mean J H (site j))) B = thirdCumulant J B j k l := by
  have hf (H : V → ℝ) : partialDeriv k (fun H => mean J H (site j)) H =
      mean J H (site j * site k) - mean J H (site j) * mean J H (site k) :=
    (mean_shift_deriv J H k (site j)).deriv
  change deriv (fun t => partialDeriv k (fun H => mean J H (site j)) (shift B l t)) 0 = _
  simp only [hf]
  have h := (mean_shift_deriv J B l (site j * site k)).sub
    ((mean_shift_deriv J B l (site j)).mul (mean_shift_deriv J B l (site k)))
  change deriv ((fun t => mean J (shift B l t) (site j * site k)) -
    (fun t => mean J (shift B l t) (site j)) * (fun t => mean J (shift B l t) (site k))) 0 = _
  rw [h.deriv]
  simp only [thirdCumulant, show shift B l 0 = B by ext u; simp [shift]]
  ring

private def rotatedEnergy (J : V → V → ℝ) (B : V → ℝ) (z : Replica V) : ℝ :=
  (∑ u, ∑ v, J u v * ∑ r, rotate (z u) r * rotate (z v) r) +
    ∑ u, (2 * B u) * rotate (z u) 0

private theorem rotated_trace_nonneg (J : V → V → ℝ) (B : V → ℝ)
    (hJ : ∀ u v, 0 ≤ J u v) (hB : ∀ u, 0 ≤ B u) (j k l : V) :
    0 ≤ ∑ z : Replica V, Real.exp (rotatedEnergy J B z) *
      (rotate (z j) 1 * rotate (z k) 2 * rotate (z l) 3) := by
  refine multiplier_trace (multiplier_mul (multiplier_exp ?_) ?_)
  · refine multiplier_add (multiplier_sum fun u _ => multiplier_sum fun v _ => ?_)
      (multiplier_sum fun u _ => multiplier_scale (multiplier_rotate u 0) (mul_nonneg (by norm_num) (hB u)))
    exact multiplier_scale
      (multiplier_sum fun r _ => multiplier_mul (multiplier_rotate u r) (multiplier_rotate v r))
      (hJ u v)
  · exact multiplier_mul
      (multiplier_mul (multiplier_rotate j 1) (multiplier_rotate k 2)) (multiplier_rotate l 3)

private def pack (x : Quad (V → Bool)) : Replica V := fun i => (x.1 i, x.2.1 i, x.2.2.1 i, x.2.2.2 i)

private def replicaEquiv : Quad (V → Bool) ≃ Replica V where
  toFun := pack
  invFun z := (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2.1, fun i => (z i).2.2.2)
  left_inv x := by rcases x with ⟨a, b, c, d⟩; rfl
  right_inv z := by funext i; rfl

omit [DecidableEq V] in
private theorem rotatedEnergy_pack (J : V → V → ℝ) (B : V → ℝ) (x : Quad (V → Bool)) :
    rotatedEnergy J B (pack x) =
      energy J B x.1 + energy J B x.2.1 + energy J B x.2.2.1 + energy J B x.2.2.2 := by
  simp only [rotatedEnergy, rotate_inner, energy]
  simp only [rotate, Matrix.cons_val_zero, pack]
  simp only [mul_add, Finset.sum_add_distrib, show ∀ a b : ℝ, (2 * a) * (b / 2) = a * b by
    intros; ring]
  ring

private def c₁ : Fin 4 → ℝ := ![1, 1, -1, -1]
private def c₂ : Fin 4 → ℝ := ![1, -1, 1, -1]
private def c₃ : Fin 4 → ℝ := ![-1, 1, 1, -1]

private def ofFour {α : Type*} (x : Fin 4 → α) : Quad α := (x 0, x 1, x 2, x 3)

private def fourEquivQuad (α : Type*) : (Fin 4 → α) ≃ Quad α where
  toFun := ofFour
  invFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  left_inv x := by funext r; fin_cases r <;> rfl
  right_inv q := by rcases q with ⟨a, b, c, d⟩; rfl

private def linearForm {α : Type*} (c : Fin 4 → ℝ) (f : α → ℝ) (x : Fin 4 → α) : ℝ :=
  (∑ r, c r * f (x r)) / 2

omit [Fintype V] [DecidableEq V] in
private theorem rotate_pack_sums (x : Fin 4 → V → Bool) (j k l : V) :
    rotate (pack (ofFour x) j) 1 * rotate (pack (ofFour x) k) 2 * rotate (pack (ofFour x) l) 3 =
      linearForm c₁ (site j) x * linearForm c₂ (site k) x * linearForm c₃ (site l) x := by
  simp [rotate, pack, ofFour, site, linearForm, c₁, c₂, c₃, Fin.sum_univ_four]
  ring

/-- Independence factors each monomial into a product of single-replica traces. -/
private theorem replica_monomial {α : Type*} [Fintype α] (w f g h : α → ℝ)
    (p : Fin 4 × Fin 4 × Fin 4) :
    (∑ x : Fin 4 → α, (∏ i, w (x i)) * (f (x p.1) * g (x p.2.1) * h (x p.2.2))) =
      ∏ i : Fin 4, ∑ y, w y * ((if i = p.1 then f y else 1) *
        (if i = p.2.1 then g y else 1) * (if i = p.2.2 then h y else 1)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 650000 in
/-- The three rows with zero row sum extract the third cumulant from four independent copies. -/
private theorem four_trace {α : Type*} [Fintype α] (w f g h : α → ℝ) :
    2 * (∑ x : Fin 4 → α, (∏ i, w (x i)) *
      (linearForm c₁ f x * linearForm c₂ g x * linearForm c₃ h x)) =
    -((∑ y, w y * (f y * g y * h y)) * (∑ y, w y) ^ 3 -
      (∑ y, w y * (f y * g y)) * (∑ y, w y * h y) * (∑ y, w y) ^ 2 -
      (∑ y, w y * (f y * h y)) * (∑ y, w y * g y) * (∑ y, w y) ^ 2 -
      (∑ y, w y * (g y * h y)) * (∑ y, w y * f y) * (∑ y, w y) ^ 2 +
      2 * (∑ y, w y * f y) * (∑ y, w y * g y) * (∑ y, w y * h y) * (∑ y, w y)) := by
  classical
  let coeff (p : Fin 4 × Fin 4 × Fin 4) := c₁ p.1 * c₂ p.2.1 * c₃ p.2.2
  let monomial (p : Fin 4 × Fin 4 × Fin 4) (x : Fin 4 → α) :=
    f (x p.1) * g (x p.2.1) * h (x p.2.2)
  have hexpand (x : Fin 4 → α) : linearForm c₁ f x * linearForm c₂ g x * linearForm c₃ h x =
      (∑ p, coeff p * monomial p x) / 8 := by
    have hmul : (∑ i, c₁ i * f (x i)) * (∑ i, c₂ i * g (x i)) * (∑ i, c₃ i * h (x i)) =
        ∑ p, coeff p * monomial p x := by
      have hfg : (∑ i, c₁ i * f (x i)) * (∑ i, c₂ i * g (x i)) =
          ∑ a, ∑ b, (c₁ a * f (x a)) * (c₂ b * g (x b)) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      rw [hfg]
      simp only [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      dsimp [coeff, monomial]
      ring
    unfold linearForm
    rw [← hmul]
    ring
  have hcomm : (∑ x : Fin 4 → α, (∏ i, w (x i)) * (∑ p, coeff p * monomial p x)) =
      ∑ p, ∑ x : Fin 4 → α, (∏ i, w (x i)) * (coeff p * monomial p x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [hexpand, ← mul_div_assoc, ← Finset.sum_div, hcomm]
  have hp (p : Fin 4 × Fin 4 × Fin 4) :
      (∑ x : Fin 4 → α, (∏ i, w (x i)) * (coeff p * monomial p x)) =
        coeff p * ∏ i : Fin 4, ∑ y, w y * ((if i = p.1 then f y else 1) *
          (if i = p.2.1 then g y else 1) * (if i = p.2.2 then h y else 1)) := by
    rw [← replica_monomial w f g h p, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [monomial]
    ring
  simp only [hp]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.prod_univ_four,
    coeff, c₁, c₂, c₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp (disch := decide) only [if_pos, if_neg, one_mul, mul_one]
  ring

private theorem cumulant_nonpos (J : V → V → ℝ) (B : V → ℝ)
    (hJ : ∀ u v, 0 ≤ J u v) (hB : ∀ u, 0 ≤ B u) (j k l : V) :
    thirdCumulant J B j k l ≤ 0 := by
  have htrace := rotated_trace_nonneg J B hJ hB j k l
  let e := (fourEquivQuad (V → Bool)).trans (replicaEquiv (V := V))
  let w (x : V → Bool) := Real.exp (energy J B x)
  have he (x : Fin 4 → V → Bool) : Real.exp (rotatedEnergy J B (e x)) = ∏ r, w (x r) := by
    change Real.exp (rotatedEnergy J B (pack (ofFour x))) = _
    simp [rotatedEnergy_pack, ofFour, Real.exp_add, Fin.prod_univ_four, w]
  have hrotate (x : Fin 4 → V → Bool) :
      rotate (e x j) 1 * rotate (e x k) 2 * rotate (e x l) 3 =
        linearForm c₁ (site j) x * linearForm c₂ (site k) x * linearForm c₃ (site l) x :=
    rotate_pack_sums x j k l
  rw [← e.sum_comp (fun z => Real.exp (rotatedEnergy J B z) *
    (rotate (z j) 1 * rotate (z k) 2 * rotate (z l) 3))] at htrace
  simp only [he, hrotate] at htrace
  have hpoly := four_trace w (site j) (site k) (site l)
  have hmul : 0 ≤ - (tally J B (fun _ => 1) ^ 4 * thirdCumulant J B j k l) := by
    refine (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) htrace).trans_eq (hpoly.trans ?_)
    have hz := (partition_pos J B).ne'
    simp only [thirdCumulant, mean, Pi.mul_def]
    simp only [tally, mul_one] at hz ⊢
    change (∑ x, w x) ≠ 0 at hz
    change _ = -((∑ x, w x) ^ 4 * _)
    simp only [w] at hz
    field_simp
    ring
  exact nonpos_of_mul_nonpos_right (neg_nonneg.mp hmul) (pow_pos (partition_pos J B) 4)

end FiniteModel

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Vertex (V : Type*) [Fintype V] := {v : V // v ∈ (Finset.univ : Finset V)}

private def vertexEquiv (V : Type*) [Fintype V] : Vertex V ≃ V where
  toFun := Subtype.val
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def configEquiv (V : Type*) [Fintype V] : (V → Bool) ≃ (Vertex V → Bool) where
  toFun x v := x v.1
  invFun x v := x ⟨v, Finset.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def graphCoupling (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (u v : V) : ℝ :=
  if G.Adj u v then β / 2 else 0

private theorem weight_eq (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (B : V → ℝ)
    (x : V → Bool) :
    isingWeight G β B ∅ Finset.univ (configEquiv V x) =
      Real.exp (energy (graphCoupling G β) B x) := by
  simp only [isingWeight, Finset.notMem_empty, false_implies, implies_true, if_true]
  congr 1
  have hfield : (∑ u : Vertex V, B u.1 * spin (x u.1)) = ∑ u : V, B u * spin (x u) :=
    (vertexEquiv V).sum_comp (fun u : V => B u * spin (x u))
  have hedge : (∑ u : Vertex V, ∑ v : V, if G.Adj u.1 v then spin (x u.1) * spin (x v) else 0) =
      ∑ u : V, ∑ v : V, if G.Adj u v then spin (x u) * spin (x v) else 0 :=
    (vertexEquiv V).sum_comp (fun u : V => ∑ v : V,
      if G.Adj u v then spin (x u) * spin (x v) else 0)
  have hinner (u : V) :
      (∑ v : Vertex V, if G.Adj u v.1 then spin (x u) * spin (x v.1) else 0) =
        ∑ v : V, if G.Adj u v then spin (x u) * spin (x v) else 0 :=
    (vertexEquiv V).sum_comp (fun v : V => if G.Adj u v then spin (x u) * spin (x v) else 0)
  simp only [configEquiv, Equiv.coe_fn_mk, hfield, hinner, hedge]
  have hterm (u v : V) : graphCoupling G β u v * (spin (x u) * spin (x v)) =
      β / 2 * (if G.Adj u v then spin (x u) * spin (x v) else 0) := by
    by_cases h : G.Adj u v <;> simp [graphCoupling, h]
  simp only [energy, hterm, ← Finset.mul_sum]
  ring

private theorem localMag_eq_mean (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (j : V) :
    localMag G β j = fun B => mean (graphCoupling G β) B (site j) := by
  funext B
  simp only [localMag, magOn, IsingLTL.FreeEntropy.pairing, isingOn]
  let e := configEquiv V
  rw [← e.sum_comp (fun x => isingWeight G β B ∅ Finset.univ x), ← e.sum_comp]
  have hspin (x : V → Bool) : spinOf Finset.univ (e x) j = spin (x j) := by
    simp [spinOf, e, configEquiv]
  simp only [hspin, e, weight_eq, mean, tally, site, mul_one, ← Finset.sum_div, ← mul_div_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm (spin (x j))]

end Graph

end IsingGHS

open IsingGHS in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (hβ : 0 ≤ β)
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i) (j k l : V) :
    partialDeriv l (partialDeriv k (localMag G β j)) B ≤ 0 := by
  rw [localMag_eq_mean, mixed_eq_cumulant]
  apply cumulant_nonpos _ B _ hB
  intro u v
  unfold graphCoupling
  split_ifs <;> positivity
