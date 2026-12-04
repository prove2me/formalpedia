-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_uAction_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:29:15.819267+00:00
-- url     : https://prove2.me/submissions/8805d428-3f51-49f2-9483-e60e4cd5d2b4

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_3c.hex_46.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_uAction_integrated
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {v : CuspL2 μ} (hs : (isExpLieAlgebra K n).IsSmoothVector (archRepT μ) v)
    {Φ : normOneGL K n → ℂ} (hΦc : Continuous Φ) {κ : archGroup K n → ℂ}
    (hκt : (isExpLieAlgebra K n).IsTestFunction κ) (hκv : (archRepT μ).integrated ν κ v = v)
    (hΦκ : ∀ y, Φ y = ∫ a, κ a * Φ (y * archP K n a) ∂ν) (u : UEnv K n) :
    ∃ γ : archGroup K n → ℂ, (isExpLieAlgebra K n).IsTestFunction γ ∧
      ((isExpLieAlgebra K n).uAction (archRepT μ) u ⟨v, hs⟩ : CuspL2 μ) =
        (archRepT μ).integrated ν γ v ∧
      ∀ y : normOneGL K n, ((isExpLieAlgebra K n).rightUAction (F := ℂ) u
          ⟨fun x => Φ (y * archP K n x), isSmoothFun_slice ν hΦc hκt hΦκ y⟩ : archGroup K n → ℂ) =
        fun x => ∫ a, Φ (y * archP K n (x * a)) * γ a ∂ν := by
  obtain ⟨γ, hγ, hvec, hfun⟩ := (isExpLieAlgebra K n).exists_uAction_integrated ν (archRepT μ) u hκt
  refine ⟨γ, hγ, ?_, fun y => ?_⟩
  · have e : (⟨v, hs⟩ : (isExpLieAlgebra K n).smoothVectors (archRepT μ)) =
        ⟨(archRepT μ).integrated ν κ v,
          (isExpLieAlgebra K n).isSmoothVector_integrated (archRepT μ) ν hκt v⟩ :=
      Subtype.ext hκv.symm
    exact (congrArg (fun w => ((isExpLieAlgebra K n).uAction (archRepT μ) u w : CuspL2 μ)) e).trans
      (hvec v)
  · have hΨ : Continuous (fun x : archGroup K n => Φ (y * archP K n x)) :=
      hΦc.comp (continuous_const.mul continuous_archP)
    have e : (⟨fun x => Φ (y * archP K n x), isSmoothFun_slice ν hΦc hκt hΦκ y⟩ :
        (isExpLieAlgebra K n).smoothFuns (F := ℂ)) =
        ⟨fun g => ∫ a, (fun x : archGroup K n => Φ (y * archP K n x)) (g * a) * κ a ∂ν,
          (isExpLieAlgebra K n).isSmoothFun_integral_mul ν hΨ hκt⟩ :=
      Subtype.ext (slice_eq_integral ν hΦκ y)
    exact (congrArg (fun f => ((isExpLieAlgebra K n).rightUAction (F := ℂ) u f :
      archGroup K n → ℂ)) e).trans (hfun _ hΨ)
end GroundTheory.Automorphic.CuspidalSpectrum
