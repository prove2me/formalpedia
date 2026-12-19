-- Prove2me | solution 1 for UniformKIV.powers_stormer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:40:14.062061+00:00
-- url     : https://prove2.me/submissions/8770a128-2829-4454-b40a-f1dea03369b0

import Mathlib

open scoped MatrixOrder
open Matrix

namespace PS

lemma frob_eq_trace {ι : Type*} [Fintype ι] (N : Matrix ι ι ℝ) :
    ∑ a, ∑ b, N a b ^ 2 = Matrix.trace (N * N.transpose) := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

lemma frob_mul_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (M U : Matrix ι ι ℝ)
    (hU : U * U.transpose = 1) :
    ∑ a, ∑ b, (M * U) a b ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, hU, Matrix.one_mul]

lemma key (p q l c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : l = p - q)
    (hc : c = l * p + l * q) : l ^ 2 ≤ |c| := by
  rw [le_abs]
  rcases le_total 0 l with h | h
  · left; subst hl hc; nlinarith
  · right; subst hl hc; nlinarith

lemma sum_abs_le {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∑ k, |c k| ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ k, c k ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun k => |c k|)
  simpa [sq_abs] using this

end PS

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∑ i, ∑ j, (CFC.sqrt A i j - CFC.sqrt B i j) ^ 2 ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) := by
  set R1 := CFC.sqrt A with hR1def
  set R2 := CFC.sqrt B with hR2def
  have hR1 : R1.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hR2 : R2.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hR1sq : R1 * R1 = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hR2sq : R2 * R2 = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  set X := R1 - R2 with hXdef
  set D := A - B with hDdef
  have hX : X.IsHermitian := hR1.isHermitian.sub hR2.isHermitian
  have hXT : X.transpose = X := by
    have := hX.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hDX : D = R1 * X + X * R2 := by
    rw [hDdef, hXdef, ← hR1sq, ← hR2sq, Matrix.mul_sub, Matrix.sub_mul]; abel
  set U : Matrix ι ι ℝ := (hX.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hUU : U * U.transpose = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U.transpose * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set w : ι → ι → ℝ := fun k => ⇑(hX.eigenvectorBasis k) with hwdef
  set l : ι → ℝ := hX.eigenvalues with hldef
  have hUw : ∀ a k, U a k = w k a := fun a k => rfl
  have hXw : ∀ k, X *ᵥ w k = l k • w k := fun k => hX.mulVec_eigenvectorBasis k
  have hww : ∀ k, w k ⬝ᵥ w k = 1 := by
    intro k
    have := congrFun (congrFun hUU' k) k
    simpa [Matrix.mul_apply, hUw, dotProduct] using this
  -- column formulas
  have hcolX : ∀ a k, (X * U) a k = l k * w k a := by
    intro a k
    have := congrFun (hXw k) a
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hUw] using this
  have hcolD : ∀ a k, (D * U) a k = (D *ᵥ w k) a := by
    intro a k
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hUw]
  -- Frobenius of X equals sum of squared eigenvalues
  have hXfrob : ∑ i, ∑ j, (R1 i j - R2 i j) ^ 2 = ∑ k, l k ^ 2 := by
    have h1 : ∑ i, ∑ j, (R1 i j - R2 i j) ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
      simp [hXdef]
    rw [h1, ← PS.frob_mul_orth X U hUU, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hcolX, mul_pow]
    rw [← Finset.mul_sum]
    have := hww k
    simp only [dotProduct, ← sq] at this
    rw [this, mul_one]
  have hDfrob : ∑ i, ∑ j, (A i j - B i j) ^ 2 = ∑ k, ∑ a, (D *ᵥ w k) a ^ 2 := by
    have h1 : ∑ i, ∑ j, (A i j - B i j) ^ 2 = ∑ i, ∑ j, D i j ^ 2 := by
      simp [hDdef]
    rw [h1, ← PS.frob_mul_orth D U hUU, Finset.sum_comm]
    simp_rw [hcolD]
  set c : ι → ℝ := fun k => w k ⬝ᵥ (D *ᵥ w k) with hcdef
  -- eigenvalue bound
  have hlc : ∀ k, l k ^ 2 ≤ |c k| := by
    intro k
    have hp := hR1.dotProduct_mulVec_nonneg (w k)
    have hq := hR2.dotProduct_mulVec_nonneg (w k)
    simp only [star_trivial] at hp hq
    apply PS.key (w k ⬝ᵥ (R1 *ᵥ w k)) (w k ⬝ᵥ (R2 *ᵥ w k)) (l k) (c k) hp hq
    · have : w k ⬝ᵥ (X *ᵥ w k) = l k := by
        rw [hXw, dotProduct_smul, hww, smul_eq_mul, mul_one]
      rw [← this, hXdef, Matrix.sub_mulVec, dotProduct_sub]
    · have hwX : w k ᵥ* X = l k • w k := by
        rw [← Matrix.mulVec_transpose, hXT, hXw]
      rw [hcdef]
      simp only
      rw [hDX, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hXw, Matrix.mulVec_smul, dotProduct_smul, Matrix.dotProduct_mulVec (w k) X, hwX,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hcD : ∀ k, c k ^ 2 ≤ ∑ a, (D *ᵥ w k) a ^ 2 := by
    intro k
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w k) (D *ᵥ w k)
    have h1 := hww k
    simp only [dotProduct, ← sq] at h1
    rw [h1, one_mul] at this
    simpa [hcdef, dotProduct] using this
  calc ∑ i, ∑ j, (R1 i j - R2 i j) ^ 2 = ∑ k, l k ^ 2 := hXfrob
    _ ≤ ∑ k, |c k| := Finset.sum_le_sum fun k _ => hlc k
    _ ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ k, c k ^ 2) := PS.sum_abs_le c
    _ ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) := by
      rw [hDfrob]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => hcD k)) (Real.sqrt_nonneg _)
