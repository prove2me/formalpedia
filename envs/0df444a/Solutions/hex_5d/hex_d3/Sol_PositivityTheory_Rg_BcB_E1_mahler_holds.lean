-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.mahler_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:11.953928+00:00
-- url     : https://prove2.me/submissions/1b3bce7e-9282-4352-8492-1a0a85d8bd88

import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_0f.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_MahlerFinal
import Theorems.hex_46.hex_d9.Thm_PositivityTheory_Rg_BcB_E1_mahlerC_holds
import Theorems.hex_33.hex_7a.Thm_PositivityTheory_Rg_BcB_D1_mahler_of_c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
open D1
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution : Mahler := mahler_of_c mahlerC_holds
end PositivityTheory.Rg.BcB.E1
