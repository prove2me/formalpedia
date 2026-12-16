-- Prove2me | solution 1 for GlobalTheory.JR.UnitStep.matchAt_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:10.012497+00:00
-- url     : https://prove2.me/submissions/cbd59bd9-dd8b-4eb9-920d-f4501ba9f351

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
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_JR_UnitStep_qU_of_hasInv
import Theorems.hex_9f.hex_88.Thm_GlobalTheory_JR_UnitStep_orbG_mul
import Theorems.hex_c7.hex_f6.Thm_GlobalTheory_JR_UnitStep_orbU_mul
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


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
namespace GlobalTheory.JR.UnitStep
theorem _root_.solution [Unram F E] {r : ℕ} (M : Meas (r + 1) F E) (φ : F → ℂ) {f' : Gl (r + 1) F → ℂ}
    {f : Hn (r + 1) F E → ℂ} {a : Inv (r + 1) F} (h0 : φ (mom (sec a) 0) ≠ 0)
    (h : MatchAt M (fun Y => φ (mom Y 0) * f' Y) (fun X => φ (qU X) * f X) a) : MatchAt M f' f a := by
  refine ⟨fun X hX => ?_, fun hn => ?_⟩
  · have := h.1 X hX
    rw [orbG_mul, orbU_mul, qU_of_hasInv hX] at this
    exact mul_left_cancel₀ h0 this
  · have := h.2 hn
    rw [orbG_mul] at this
    exact (mul_eq_zero.1 this).resolve_left h0
end GlobalTheory.JR.UnitStep
