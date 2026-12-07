-- Prove2me | solution 1 for UpperTheory.V.Fb.zfin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:11:26.469738+00:00
-- url     : https://prove2.me/submissions/c63f7f2c-5ffa-4198-afef-1a92e3288cb3

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Theorems.hex_74.hex_75.Thm_UpperTheory_V_Fb_Zalg_eq_span
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
variable {E a}
namespace UpperTheory.V.Fb
theorem _root_.solution (φ : TR.Sm E a) :
    FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (TR.Sm E a) => z φ) '' TR.Zalg E a)) ↔
      IsZFinite (smEq E a φ) := by
  have e : (Submodule.span ℂ ((fun z : Module.End ℂ (TR.Sm E a) => z φ) '' TR.Zalg E a)).map (smEq E a).toLinearMap =
      Submodule.span ℂ ((fun z => uAction z (smEq E a φ)) '' ((isExpLieAlgebra E a).centerU : Set (UEnv E a))) := by
    have h1 : (fun z : Module.End ℂ (TR.Sm E a) => z φ) '' TR.Zalg E a =
        (Subalgebra.toSubmodule (TR.Zalg E a)).map (LinearMap.applyₗ φ) := rfl
    rw [h1, Submodule.span_eq, Zalg_eq_span, Submodule.map_span, Submodule.map_span, Set.image_image, Set.image_image]
    rfl
  rw [IsZFinite, ← e]
  exact ⟨fun _ => inferInstance, fun h => Module.Finite.equiv ((smEq E a).submoduleMap _).symm⟩
end UpperTheory.V.Fb
