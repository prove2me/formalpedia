-- Prove2me | solution 1 for GlobalTheory.JR.UnitStep.wS_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:23:46.321063+00:00
-- url     : https://prove2.me/submissions/a280f689-f2ab-427c-b64e-91f12b329808

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_a2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchStepOfOneLeNormStatement
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchOfDenseSeparableStatement
import Definitions.hex_3c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PartialFourierPreservesTestFixesUnitStatement
import Definitions.hex_15.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Sl2GeneratedWeylUnipotentStatement
import Definitions.hex_fc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeilRepSL2GlBorderedBlockStatement
import Definitions.hex_86.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeilRepSL2HermitianBlockStatement
import Definitions.hex_29.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedStandardAddCharConductorPropertiesStatement
import Definitions.hex_fd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchingAddStatement
import Definitions.hex_0d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitStep
variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E]
theorem solution : (wS F)⁻¹ = wS F * wS F * wS F := by
  apply Subtype.ext
  show Matrix.adjugate !![(0 : F), 1; -1, 0] = !![(0 : F), 1; -1, 0] * !![(0 : F), 1; -1, 0] * !![(0 : F), 1; -1, 0]
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
