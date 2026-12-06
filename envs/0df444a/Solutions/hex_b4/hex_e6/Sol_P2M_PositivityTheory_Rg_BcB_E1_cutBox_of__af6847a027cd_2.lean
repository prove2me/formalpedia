-- Prove2me | solution 2 for P2M_PositivityTheory_Rg_BcB_E1_cutBox_of__af6847a027cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:47.582995+00:00
-- url     : https://prove2.me/submissions/b1d499b6-98b0-45c5-af57-274d2fb33f34

import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Theorems.hex_16.hex_2d.Thm_PositivityTheory_Rg_BcB_E1_cutBox_of
import Theorems.hex_2a.hex_d1.Thm_PositivityTheory_Rg_BcB_E1_degCell_of
import Theorems.hex_c9.hex_cf.Thm_PositivityTheory_Rg_BcB_E1_torNorm_holds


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
theorem _root_.solution (h1 : DegBasis) (h2 : DegAdelic) (h3 : DegBdd) : CutBox := cutBox_of (degCell_of h1 h2 h3 torNorm_holds)
end PositivityTheory.Rg.BcB.E1
