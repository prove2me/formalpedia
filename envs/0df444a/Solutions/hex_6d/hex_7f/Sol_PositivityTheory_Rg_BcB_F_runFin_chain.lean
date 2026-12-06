-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.runFin_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:39:38.045151+00:00
-- url     : https://prove2.me/submissions/bccf22e5-9900-4d09-9e83-1edd1d041773

import Definitions.hex_b5.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DataExOf
import Definitions.hex_e5.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DiagCommOf
import Definitions.hex_52.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupAlgPf
import Definitions.hex_5d.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PeakTraceBoundHolds
import Definitions.hex_d5.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_RunFinChain
import Theorems.hex_9b.hex_a9.Thm_PositivityTheory_Rg_BcB_F_F5_runFin_of
import Theorems.hex_0f.hex_00.Thm_PositivityTheory_Rg_BcB_F_dataEx_of
import Theorems.hex_a1.hex_1e.Thm_PositivityTheory_Rg_BcB_F_diagComm_of
import Theorems.hex_9c.hex_e9.Thm_PositivityTheory_Rg_BcB_F_genToData
import Theorems.hex_aa.hex_c6.Thm_PositivityTheory_Rg_BcB_F_peak_trace_bound_holds
import Theorems.hex_dc.hex_36.Thm_PositivityTheory_Rg_BcB_F_runFin_of
import Theorems.hex_f3.hex_f1.Thm_PositivityTheory_Rg_BcB_F_runT_of
import Theorems.hex_b9.hex_61.Thm_PositivityTheory_Rg_BcB_F_setupAlg
import Theorems.hex_ce.hex_50.Thm_PositivityTheory_Rg_BcB_F_setupEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution (hF : F5.FinFam) (hW : WeightEx) (hQ : PermSat) (hD : Eig.DiagAlg) (hG : GenEx) : One.RunFin :=
  F5.runFin_of (runT_of peak_trace_bound_holds (setupEx_of setupAlg (dataEx_of (diagComm_of hD) genToData hG))) hF hW hQ
end PositivityTheory.Rg.BcB.F
