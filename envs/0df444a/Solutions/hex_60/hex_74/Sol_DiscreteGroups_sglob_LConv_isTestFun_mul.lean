-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.isTestFun_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:18:35.808055+00:00
-- url     : https://prove2.me/submissions/9085e0a8-0133-41b4-b5cc-4fa1bba23366

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open GroundTheory.Automorphic.GLnLocal (congruenceSubgroup isOpen_congruenceSubgroup isCompact_congruenceSubgroup)
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (ψ : AddChar k Circle)
variable {ψ}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (x : WT (m := m) ψ) (W : GL (Fin m) k → ℂ)
    (hW : ∀ u ∈ unipB k (Fin m), ∀ g, W (u * g) = (ψ⁻¹ (superDiag u) : ℂ) * W g) (hlc : IsLocallyConstant W) :
    IsTestFun fun g => (x : GL (Fin m) k → ℂ) g * W g := by
  obtain ⟨h1, h2, C, hC, h3⟩ := x.2
  refine ⟨fun u hu g => ?_, h2.mul hlc, C, hC, fun g hg => h3 g (left_ne_zero_of_mul hg)⟩
  have hpp : (ψ (superDiag u) : ℂ) * ((ψ⁻¹ : AddChar k Circle) (superDiag u) : ℂ) = 1 := by
    rw [AddChar.inv_apply', Circle.coe_inv]
    exact mul_inv_cancel₀ (Circle.coe_ne_zero _)
  beta_reduce
  rw [h1 u hu, hW u hu]
  linear_combination ((x : GL (Fin m) k → ℂ) g * W g) * hpp
end DiscreteGroups.sglob.LConv
