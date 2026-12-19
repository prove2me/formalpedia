-- Prove2me | solution 1 for CVQKD.Purification.vec_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:34.677223+00:00
-- url     : https://prove2.me/submissions/64a2baf4-fc60-4fb7-8c8f-b18b65917adc

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

noncomputable section

/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open CVQKD
open CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [DecidableEq I]

theorem solution (W C : Matrix I I ℂ) :
    (W ⊗ₖ W.map (starRingEnd ℂ)) *ᵥ (CVQKD.Purification.vec C : I × I → ℂ) =
      (CVQKD.Purification.vec (W * C * Wᴴ) : I × I → ℂ) := by
  funext ab
  rcases ab with ⟨a,b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.map_apply, vec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring
