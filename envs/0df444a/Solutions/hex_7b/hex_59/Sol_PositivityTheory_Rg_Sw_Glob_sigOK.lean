-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.sigOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:35.288592+00:00
-- url     : https://prove2.me/submissions/3a712fbe-55b3-4a3f-be24-73a07e7b7741

import Definitions.hex_07.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigOKOf
import Definitions.hex_3b.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_WittLt
import Definitions.hex_3b.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_WittEq
import Definitions.hex_f3.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SigTop
import Theorems.hex_e9.hex_79.Thm_PositivityTheory_Rg_Sw_Glob_WEq_wittLBeq
import Theorems.hex_b9.hex_29.Thm_PositivityTheory_Rg_Sw_Glob_sigOK_of
import Theorems.hex_d2.hex_ce.Thm_PositivityTheory_Rg_Sw_Glob_wittLBeq
import Theorems.hex_6b.hex_c9.Thm_PositivityTheory_Rg_Sw_Glob_wittLBlt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : SigOK := sigOK_of wittLBlt wittLBeq
end PositivityTheory.Rg.Sw.Glob
