-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.bumpB_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:45.145476+00:00
-- url     : https://prove2.me/submissions/5aaeb67d-0db3-4e0c-b608-680ccb9f92b8

import Definitions.hex_46.hex_40.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAOf
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Definitions.hex_b9.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_BumpAFin
import Theorems.hex_87.hex_a3.Thm_PositivityTheory_ThKG_Loc_Bump_archHeis_of
import Theorems.hex_57.hex_a6.Thm_PositivityTheory_ThKG_Loc_Bump_archSlice_of
import Theorems.hex_19.hex_29.Thm_PositivityTheory_ThKG_Loc_Bump_bumpB_of
import Theorems.hex_e3.hex_53.Thm_PositivityTheory_ThKG_Loc_Bump_eiDense_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKF
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (h₁ : StabEx) (h₂ : ArchOp) (h₃ : Slice) (h₄ : ArchUniq) (h₅ : SchInt) (h₆ : MixAB) : BumpB :=
  bumpB_of h₂ (eiDense_of h₅) (archSlice_of h₁ h₂ h₃ archHeis_of h₄ h₅) h₆
end PositivityTheory.ThKG.Loc.Bump
