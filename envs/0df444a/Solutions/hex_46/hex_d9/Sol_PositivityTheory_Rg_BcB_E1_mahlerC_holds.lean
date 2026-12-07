-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.mahlerC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:33.431785+00:00
-- url     : https://prove2.me/submissions/73df7d9b-6f87-483f-9091-f6fce47948de

import Definitions.hex_77.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_Mahler
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_0f.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_MahlerFinal
import Theorems.hex_96.hex_33.Thm_PositivityTheory_Rg_BcB_D1_degAdelic
import Theorems.hex_19.hex_81.Thm_PositivityTheory_Rg_BcB_D1_degBasis
import Theorems.hex_da.hex_86.Thm_PositivityTheory_Rg_BcB_D1_degBdd
import Theorems.hex_2f.hex_d7.Thm_PositivityTheory_Rg_BcB_D1_degRat
import Theorems.hex_27.hex_f8.Thm_PositivityTheory_Rg_BcB_E1_mahlerC_of_deg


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
theorem _root_.solution : MahlerC := mahlerC_of_deg degBasis degAdelic degBdd degRat
end PositivityTheory.Rg.BcB.E1
