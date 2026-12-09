-- Prove2me | solution 1 for WalkingCat.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:40:56.224479+00:00
-- url     : https://prove2.me/submissions/f661aae6-6fe8-4966-bdeb-1c98299620de

import Mathlib
import Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates
import Definitions.hex_94.hex_1c.Def_WalkingCat_Fig8Circuits

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace WalkingCat
open Matrix
open scoped Kronecker

lemma expPi4 : Complex.exp (↑Real.pi / 4 * Complex.I) = ((√2 : ℝ) : ℂ) / 2 + ((√2 : ℝ) : ℂ) / 2 * Complex.I := by
  rw [show (↑Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

lemma sqrt_two_sub : √(2 - √2) = (√2 - 1) * √(2 + √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  rw [← Real.sqrt_sq (show 0 ≤ √2 - 1 by linarith), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; linear_combination (-√2) * h2

lemma sqrt_two_add_pos : 0 < √(2 + √2) := Real.sqrt_pos.2 (by positivity)

lemma ne_re (z : ℂ) (h : z.re ≠ 0) : z ≠ 0 := fun h' => h (by simp [h'])
lemma ne_im (z : ℂ) (h : z.im ≠ 0) : z ≠ 0 := fun h' => h (by simp [h'])

/-- `a = √(2+√2)`, `b = √(2-√2)` as complex numbers. -/
noncomputable abbrev ca : ℂ := ((√(2 + √2) : ℝ) : ℂ)
noncomputable abbrev cb : ℂ := ((√(2 - √2) : ℝ) : ℂ)

lemma c1 : (ca + Complex.I * cb) / 4 ≠ 0 := ne_re _ (by simp; exact sqrt_two_add_pos.ne')
lemma c2 : (cb - Complex.I * ca) / 4 ≠ 0 := ne_im _ (by simp; exact sqrt_two_add_pos.ne')
lemma c3 : (cb + Complex.I * ca) / 4 ≠ 0 := ne_im _ (by simp; exact sqrt_two_add_pos.ne')
lemma c4 : (ca - Complex.I * cb) / 4 ≠ 0 := ne_re _ (by simp; exact sqrt_two_add_pos.ne')

lemma hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
lemma hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
lemma hI4 : Complex.I ^ 4 = 1 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
lemma hr3 : ((√2 : ℝ) : ℂ) ^ 3 = 2 * ((√2 : ℝ) : ℂ) := by rw [pow_succ, hr2]
lemma hr0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'


abbrev W2 := Fin 2 × Fin 2
abbrev W4 := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- Operator acting as `X` on wires `(h₂, q₁)` and `Y` on wires `(h₁, q₂)`. -/
def lift (X Y : Matrix W2 W2 ℂ) : Matrix W4 W4 ℂ :=
  Matrix.of fun r s => X (r.1.2, r.2.1) (s.1.2, s.2.1) * Y (r.1.1, r.2.2) (s.1.1, s.2.2)

def liftR (U V : Matrix W2 (Fin 2) ℂ) : Matrix W4 W2 ℂ :=
  Matrix.of fun r s => U (r.1.2, r.2.1) s.1 * V (r.1.1, r.2.2) s.2

lemma lift_mul (X Y X' Y' : Matrix W2 W2 ℂ) : lift X Y * lift X' Y' = lift (X * X') (Y * Y') := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
  simp only [lift, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma lift_mul_liftR (X Y : Matrix W2 W2 ℂ) (U V : Matrix W2 (Fin 2) ℂ) :
    lift X Y * liftR U V = liftR (X * U) (Y * V) := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨e, f⟩
  simp only [lift, liftR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma op4_eq (a b c d : Matrix (Fin 2) (Fin 2) ℂ) : op4 a b c d = lift (b ⊗ₖ c) (a ⊗ₖ d) := by
  ext ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
  simp only [op4, lift, Matrix.of_apply, Matrix.kroneckerMap_apply]
  ring

lemma one_eq : (1 : Matrix W4 W4 ℂ) = lift 1 1 := by
  have h := op4_eq 1 1 1 1
  simp only [op4, Matrix.one_kronecker_one] at h
  exact h

lemma lift_add_left (X X' Y : Matrix W2 W2 ℂ) : lift (X + X') Y = lift X Y + lift X' Y := by
  ext r s; simp [lift, add_mul]
lemma lift_add_right (X Y Y' : Matrix W2 W2 ℂ) : lift X (Y + Y') = lift X Y + lift X Y' := by
  ext r s; simp [lift, mul_add]
lemma lift_smul_left (z : ℂ) (X Y : Matrix W2 W2 ℂ) : lift (z • X) Y = z • lift X Y := by
  ext r s; simp [lift, mul_assoc]
lemma lift_smul_right (z : ℂ) (X Y : Matrix W2 W2 ℂ) : lift X (z • Y) = z • lift X Y := by
  ext r s; simp [lift]; ring
lemma neg_lift1 (X : Matrix W2 W2 ℂ) : -lift X 1 = lift (-X) 1 := by
  ext r s; simp [lift]
lemma neg_lift2 (Y : Matrix W2 W2 ℂ) : -lift 1 Y = lift 1 (-Y) := by
  ext r s; simp [lift]

lemma measProj_left (X : Matrix W2 W2 ℂ) (o : Bool) :
    measProj (lift X 1) o = lift (measProj X o) 1 := by
  simp only [measProj, one_eq, lift_add_left, lift_smul_left]
lemma measProj_right (Y : Matrix W2 W2 ℂ) (o : Bool) :
    measProj (lift 1 Y) o = lift 1 (measProj Y o) := by
  simp only [measProj, one_eq, lift_add_right, lift_smul_right]
lemma ifN_left (X : Matrix W2 W2 ℂ) (o : Bool) :
    ifNontrivial o (lift X 1) = lift (ifNontrivial o X) 1 := by
  cases o <;> simp [ifNontrivial, one_eq]
lemma ifN_right (Y : Matrix W2 W2 ℂ) (o : Bool) :
    ifNontrivial o (lift 1 Y) = lift 1 (ifNontrivial o Y) := by
  cases o <;> simp [ifNontrivial, one_eq]

/-- Pair circuit of Fig. 8(c) on one (cat, data) pair. -/
noncomputable def PC (a b : Bool) : Matrix W2 W2 ℂ :=
  ifNontrivial b (pauliZ ⊗ₖ pauliZ) * measProj (pauliX ⊗ₖ 1) b *
    ifNontrivial a (pauliZ ⊗ₖ gateS) * measProj (pauliY ⊗ₖ pauliZ) a * (1 ⊗ₖ gateS)

/-- Pair circuit of Fig. 8(d) on one (cat, data) pair. -/
noncomputable def PD (a b : Bool) : Matrix W2 W2 ℂ :=
  ifNontrivial b (pauliX ⊗ₖ pauliZ) * measProj (pauliZ ⊗ₖ 1) b *
    ifNontrivial a (pauliX ⊗ₖ gateS) * measProj (-(pauliY ⊗ₖ pauliZ)) a * (1 ⊗ₖ gateS)

lemma circuitC_eq (m : Bool × Bool × Bool × Bool) :
    circuitC m = lift (PC m.1 m.2.2.2) (PC m.2.1 m.2.2.1) := by
  simp only [circuitC, op4_eq, Matrix.one_kronecker_one, measProj_left, measProj_right, ifN_left,
    ifN_right, lift_mul, one_mul, mul_one, PC, Matrix.mul_assoc]

lemma circuitD_eq (m : Bool × Bool × Bool × Bool) :
    circuitD m = lift (PD m.1 m.2.2.2) (PD m.2.1 m.2.2.1) := by
  simp only [circuitD, op4_eq, Matrix.one_kronecker_one, neg_lift1, neg_lift2, measProj_left, measProj_right,
    ifN_left, ifN_right, lift_mul, one_mul, mul_one, PD, Matrix.mul_assoc]

def inM (v : Fin 2 → ℂ) : Matrix W2 (Fin 2) ℂ := Matrix.of fun p q => v p.1 * if p.2 = q then 1 else 0

noncomputable def cf : Bool → Bool → ℂ
  | false, false => (ca + Complex.I * cb) / 4
  | false, true => (cb - Complex.I * ca) / 4
  | true, false => (cb + Complex.I * ca) / 4
  | true, true => (ca - Complex.I * cb) / 4

lemma cf_ne (a b : Bool) : cf a b ≠ 0 := by
  cases a <;> cases b
  exacts [c1, c2, c3, c4]


set_option maxHeartbeats 2000000 in
lemma pairC (a b : Bool) : PC a b * inM ketH = cf a b • (inM ketPlus * gateT) := by
  cases a <;> cases b <;>
  (
    have := hr2; have := hr0
    ext ⟨h, q⟩ q'
    fin_cases h <;> fin_cases q <;> fin_cases q' <;>
    simp [PC, PD, inM, cf, ifNontrivial, measProj, pauliX, pauliY, pauliZ, gateS, gateT, ketH, ketPlus, ketZero,
      PauliMatrix.pauliMatrix, ca, cb, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, expPi4, sqrt_two_sub] <;>
    field_simp <;> ring_nf <;> simp only [hr2, hr3, hI3, hI4, Complex.I_sq] <;> ring_nf)

set_option maxHeartbeats 2000000 in
lemma pairD (a b : Bool) : PD a b * inM ketH = cf a b • (inM ketZero * gateT) := by
  cases a <;> cases b <;>
  (
    have := hr2; have := hr0
    ext ⟨h, q⟩ q'
    fin_cases h <;> fin_cases q <;> fin_cases q' <;>
    simp [PC, PD, inM, cf, ifNontrivial, measProj, pauliX, pauliY, pauliZ, gateS, gateT, ketH, ketPlus, ketZero,
      PauliMatrix.pauliMatrix, ca, cb, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, expPi4, sqrt_two_sub] <;>
    field_simp <;> ring_nf <;> simp only [hr2, hr3, hI3, hI4, Complex.I_sq] <;> ring_nf)

lemma vec_in (v : Fin 2 → ℂ) (ψ : W2 → ℂ) :
    tensorVec (tensorVec v v) ψ = liftR (inM v) (inM v) *ᵥ ψ := by
  funext ⟨⟨h₁, h₂⟩, ⟨q₁, q₂⟩⟩
  fin_cases q₁ <;> fin_cases q₂ <;>
  simp [tensorVec, liftR, inM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
  ring_nf <;> simp

lemma vec_out (v : Fin 2 → ℂ) (a b : ℂ) (ψ : W2 → ℂ) :
    liftR (a • (inM v * gateT)) (b • (inM v * gateT)) *ᵥ ψ =
      (a * b) • tensorVec (tensorVec v v) ((gateT ⊗ₖ gateT) *ᵥ ψ) := by
  funext ⟨⟨h₁, h₂⟩, ⟨q₁, q₂⟩⟩
  fin_cases q₁ <;> fin_cases q₂ <;>
  simp [tensorVec, liftR, inM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.kroneckerMap_apply] <;> ring_nf

end WalkingCat

open WalkingCat Matrix
open scoped Kronecker

theorem solution :
    Implements circuitC (tensorVec ketH ketH) (tensorVec ketPlus ketPlus) (gateT ⊗ₖ gateT) ∧
    Implements circuitD (tensorVec ketH ketH) (tensorVec ketZero ketZero) (gateT ⊗ₖ gateT) := by
  constructor
  · intro m
    refine ⟨cf m.1 m.2.2.2 * cf m.2.1 m.2.2.1, mul_ne_zero (cf_ne _ _) (cf_ne _ _), fun ψ => ?_⟩
    rw [vec_in, Matrix.mulVec_mulVec, circuitC_eq, lift_mul_liftR, pairC, pairC, vec_out]
  · intro m
    refine ⟨cf m.1 m.2.2.2 * cf m.2.1 m.2.2.1, mul_ne_zero (cf_ne _ _) (cf_ne _ _), fun ψ => ?_⟩
    rw [vec_in, Matrix.mulVec_mulVec, circuitD_eq, lift_mul_liftR, pairD, pairD, vec_out]
