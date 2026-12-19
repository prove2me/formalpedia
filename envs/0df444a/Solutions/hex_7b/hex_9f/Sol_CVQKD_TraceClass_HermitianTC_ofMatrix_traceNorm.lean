-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.ofMatrix_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:35.266561+00:00
-- url     : https://prove2.me/submissions/352a1622-925d-4c9a-86cc-851ce573699f

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_e9.hex_5d.Thm_CVQKD_Finite_traceNorm_eq_trace_posPart_add_trace_negPart
import Theorems.hex_6e.hex_d8.Thm_HermitianMat_negPart_nonneg
import Theorems.hex_4e.hex_53.Thm_HermitianMat_posPart_add_negPart
import Theorems.hex_b7.hex_db.Thm_HermitianMat_posPart_nonneg
import Theorems.hex_c5.hex_41.Thm_Matrix_PosSemidef_traceNorm_eq_trace
import Theorems.hex_15.hex_f9.Thm_Matrix_traceNorm_add_le

noncomputable section

section
/-! Exact agreement between the new Hermitian trace norm and the established
unhalved matrix trace norm. The upper bound uses the existing finite spectral
positive/negative decomposition; the lower bound tests every positive
decomposition of the actual operator. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem matrixOf_traceNorm_positive {T : HermitianTC (EuclideanSpace ℂ I)} (hT : Positive T) :
    (matrixOf T).traceNorm = realTrace T := by
  have h := congrArg (RCLike.re (K := ℂ)) (matrixOf_positive hT).traceNorm_eq_trace
  simp only [RCLike.ofReal_re] at h
  change (matrixOf T).traceNorm = (matrixOf T).trace.re at h
  exact h.trans (matrixOf_trace T)

private theorem matrix_traceNorm_le (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).traceNorm ≤ traceNorm T := by
  apply le_traceNorm
  intro A B hA hB hT
  rw [hT, map_sub, sub_eq_add_neg]
  exact (Matrix.traceNorm_add_le _ _).trans (by
    rw [Matrix.traceNorm_neg, matrixOf_traceNorm_positive hA, matrixOf_traceNorm_positive hB])
end CVQKD.TraceClass.HermitianTC
end

/-! Exact agreement between the new Hermitian trace norm and the established
unhalved matrix trace norm. The upper bound uses the existing finite spectral
positive/negative decomposition; the lower bound tests every positive
decomposition of the actual operator. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem solution (M : HermitianMat I ℂ) : traceNorm (ofMatrix M) = M.mat.traceNorm := by
  apply le_antisymm
  · rw [CVQKD.Finite.traceNorm_eq_trace_posPart_add_trace_negPart]
    have h := traceNorm_le_decomposition
      (ofMatrix_positive (HermitianMat.posPart_nonneg M))
      (ofMatrix_positive (HermitianMat.negPart_nonneg M))
      (by rw [← map_sub, HermitianMat.posPart_add_negPart] : ofMatrix M = ofMatrix M⁺ - ofMatrix M⁻)
    simpa only [ofMatrix_trace] using h
  · simpa only [matrixOf_ofMatrix] using matrix_traceNorm_le (ofMatrix M)
