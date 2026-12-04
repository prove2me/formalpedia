-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.Le.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:33.460332+00:00
-- url     : https://prove2.me/submissions/91e516ae-097a-4eeb-9ad7-c1da49187354

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_8d.hex_24.Thm_PositivityTheory_ThKEnd_Cusp_LocB_u_pos
import Theorems.hex_d2.hex_e3.Thm_PositivityTheory_ThKEnd_Cusp_LocB_u_lt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
namespace Le
theorem _root_.solution (h : IsUnif ϖ) {e e' : ℤ} {x : k} (hx : Le ϖ e x) (he : e' ≤ e) : Le ϖ e' x :=
  le_trans hx (zpow_le_zpow_right_of_le_one₀ (u_pos ϖ) (u_lt h).le he)
end Le
end PositivityTheory.ThKEnd.Cusp.LocB
