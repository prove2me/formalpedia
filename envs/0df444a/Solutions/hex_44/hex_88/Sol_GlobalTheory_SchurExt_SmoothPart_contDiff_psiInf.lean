-- Prove2me | solution 1 for GlobalTheory.SchurExt.SmoothPart.contDiff_psiInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:00.076895+00:00
-- url     : https://prove2.me/submissions/0bfe67d9-712b-41b8-81bc-236fb1b45279

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_JSW_IsTestInf_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_c0.hex_de.Thm_GroundTheory_Global_adelicChar_infinite
import Theorems.hex_99.hex_5c.Thm_GroundTheory_Global_continuous_infiniteTrace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.SchurExt.SmoothPart
theorem _root_.solution : ContDiff ℝ ∞ (GlobalTheory.WhitBump.psiInf (E := E)) := by
  let T : Cinf E →+ ℝ := (GroundTheory.Global.infiniteTrace E).comp (infEq E).toAddMonoidHom
  have hT : Continuous T := (GroundTheory.Global.continuous_infiniteTrace E).comp (continuous_infEq E)
  let L := AddMonoidHom.toRealLinearMap T hT
  have e : ∀ z, GlobalTheory.WhitBump.psiInf z = Complex.exp (((2 * Real.pi * (-(L z)) : ℝ) : ℂ) * Complex.I) := fun z => by
    change ((GroundTheory.Global.adelicChar E ((infEq E z, 0) : InfiniteAdeleRing E × Af E)) : ℂ) = _
    rw [GroundTheory.Global.adelicChar_infinite, Real.fourierChar_apply]
    rfl
  rw [show GlobalTheory.WhitBump.psiInf (E := E) = fun z => Complex.exp (((2 * Real.pi * (-(L z)) : ℝ) : ℂ) * Complex.I) from funext e]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul L.contDiff.neg)).mul contDiff_const)
end GlobalTheory.SchurExt.SmoothPart
