-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.matrixOf_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:22.478938+00:00
-- url     : https://prove2.me/submissions/33c397f2-bd9a-4c96-ba58-17ec5036f9c4

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_7b.hex_9f.Thm_CVQKD_TraceClass_HermitianTC_ofMatrix_traceNorm

noncomputable section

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

theorem solution (T : HermitianTC (EuclideanSpace ℂ I)) :
    (matrixOf T).traceNorm = ‖T‖ := by
  have h := ofMatrix_traceNorm (⟨matrixOf T, matrixOf_hermitian T⟩ : HermitianMat I ℂ)
  rw [ofMatrix_matrixOf] at h
  exact h.symm
