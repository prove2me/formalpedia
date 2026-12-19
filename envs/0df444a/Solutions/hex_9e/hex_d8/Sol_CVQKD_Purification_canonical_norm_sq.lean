-- Prove2me | solution 1 for CVQKD.Purification.canonical_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:33.236123+00:00
-- url     : https://prove2.me/submissions/9611e7ac-c5cc-4866-8fe7-e24369fa8b39

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

noncomputable section

section
/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
namespace CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem vec_norm_sq (C : Matrix I I ℂ) : ‖vec C‖ ^ 2 = (C * Cᴴ).trace.re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Fintype.sum_prod_type, vec_apply, RCLike.star_def]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [Complex.mul_conj, Complex.sq_norm]
end CVQKD.Purification
end

/-! Literal occupation-basis vectorization. These finite algebraic identities
do not identify a mixed invariant state with an invariant vector. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
open CVQKD
open CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution {r : Matrix I I ℂ} (hr : r.PosSemidef) :
    ‖CVQKD.Purification.vec (canonicalMatrix r)‖ ^ 2 = r.trace.re := by
  rw [vec_norm_sq, (canonicalMatrix_posSemidef r).isHermitian.eq,
    canonicalMatrix_sq hr]
