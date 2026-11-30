-- Prove2me | solution 1 for GlobalTheory.T.isDedFrac_localization_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:20:46.975808+00:00
-- url     : https://prove2.me/submissions/352828e3-ab5a-400e-ab25-9843a2470641

import Mathlib
import Definitions.hex_cb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDedFracLocalizationAway
import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDedFracLocalizationAwayStatement
import Theorems.hex_80.hex_70.Thm_GlobalTheory_Member_isDedFrac_away
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Models
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O F : Type) [CommRing O] [Field F] (β : O →+* F) (x : O), β x ≠ 0 → IsDedFrac β → ∀ (ω : Localization.Away x →+* F), ω.comp (algebraMap O (Localization.Away x)) = β → IsDedFrac ω := by
  first | exact @GlobalTheory.Member.isDedFrac_away | exact GlobalTheory.Member.isDedFrac_away | (intros; apply GlobalTheory.Member.isDedFrac_away <;> assumption)
end _root_.GlobalTheory.T
