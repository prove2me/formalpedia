-- Prove2me | solution 1 for P2M_LateralTheory_E_LevelsPf_Tp_Levels_of__3a14b85f2716
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:51:31.896158+00:00
-- url     : https://prove2.me/submissions/ad2336b2-efc1-4f43-87e0-7bc3b1f0c1a9

import Definitions.hex_75.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration
import Definitions.hex_53.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_CechLevelIso
import Theorems.hex_03.hex_6b.Thm_LateralTheory_E_LevelsPf_Tp_CechLevel_of
import Theorems.hex_81.hex_c0.Thm_LateralTheory_E_LevelsPf_Levels_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.TruncCokPf Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf LateralTheory.E.LevelsPf.Tp
namespace LateralTheory.E.LevelsPf.Tp
theorem _root_.solution (h : CechLevelIso) : LateralTheory.E.TruncCokPf.Levels := Levels_of (CechLevel_of h)
end LateralTheory.E.LevelsPf.Tp
