-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.E1.cellCover_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:44.285195+00:00
-- url     : https://prove2.me/submissions/b6593f32-f986-4c71-a125-726c7b7ac898

import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Theorems.hex_c6.hex_7b.Thm_PositivityTheory_Rg_BcB_E1_admissible_le_holds
import Theorems.hex_ed.hex_50.Thm_PositivityTheory_Rg_BcB_E1_cellCover_of
import Theorems.hex_79.hex_13.Thm_PositivityTheory_Rg_BcB_E1_conjCpt_of
import Theorems.hex_62.hex_8f.Thm_PositivityTheory_Rg_BcB_E1_cover_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution : CellCover := cellCover_of cover_holds (conjCpt_of admissible_le_holds)
end PositivityTheory.Rg.BcB.E1
