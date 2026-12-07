-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.LKW.wbc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:33.718484+00:00
-- url     : https://prove2.me/submissions/2a22b40b-8b2d-446d-ae4c-a98555e9c118

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_bc.hex_e1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChangeLifts_SplitLift
import Definitions.hex_d4.hex_b8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_NotRealComplex
import Theorems.hex_ac.hex_ea.Thm_PositivityTheory_Pf1_CLGD_K_LKW_not_real_complex
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.LKW
namespace PositivityTheory.Pf1.CLGD.K.LKW
theorem _root_.solution (h : UpperTheory.CBC.LitCBC2) : WBC := by
  intro F M _ _ _ _ _ _ hF hM hp n hn π
  rcases (h F M hp (Or.inr hF) (Or.inr hM) n hn).1 (.cx π) with ⟨η, hη, hi⟩ | ⟨P, hw, hinf, -⟩
  · exact Or.inl ⟨η, hη.1, hη.2.1, hη.2.2, hi⟩
  · cases P with
    | cx P => exact Or.inr ⟨P, hw, fun τ m hm => hinf τ m hm⟩
    | re P => exact (not_real_complex M inferInstance hM).elim
end PositivityTheory.Pf1.CLGD.K.LKW
