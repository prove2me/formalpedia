-- Prove2me | solution 1 for PositivityTheory.ThKEst.sigRapid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:30.483832+00:00
-- url     : https://prove2.me/submissions/e856e6ba-7898-4f3d-9b50-075406aac7b0

import Definitions.hex_7c.hex_a5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_WeilConv
import Definitions.hex_bd.hex_b4.Def_Development_WeilBound_ThetaLifts_FrameEstimates_OneMemLines
import Definitions.hex_d7.hex_b2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomContinuous
import Definitions.hex_08.hex_39.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IInvOfParts
import Definitions.hex_a8.hex_92.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SchrAddPt
import Definitions.hex_73.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGLin
import Definitions.hex_f0.hex_3b.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGSmooth
import Definitions.hex_b9.hex_29.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LinDer
import Definitions.hex_45.hex_33.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineGen
import Definitions.hex_cd.hex_8b.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineEx
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Definitions.hex_80.hex_a1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SigRapid
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Theorems.hex_2e.hex_4a.Thm_PositivityTheory_ThKEst_cuspRapid
import Theorems.hex_04.hex_03.Thm_PositivityTheory_ThKEst_iUMG
import Theorems.hex_a0.hex_24.Thm_PositivityTheory_ThKEst_Sq_triplePair_holds
import Theorems.hex_49.hex_d9.Thm_PositivityTheory_ThKEst_domSoU
import Theorems.hex_7d.hex_4f.Thm_PositivityTheory_ThKEst_domWeilU
import Theorems.hex_9a.hex_7e.Thm_PositivityTheory_ThKEst_domWeil_of_U
import Theorems.hex_1c.hex_a2.Thm_PositivityTheory_ThKEst_epsOf_of
import Theorems.hex_c5.hex_01.Thm_PositivityTheory_ThKEst_iInv_of
import Theorems.hex_d3.hex_74.Thm_PositivityTheory_ThKEst_sigRapid_of
import Theorems.hex_45.hex_90.Thm_PositivityTheory_ThKEst_soFin_of
import Theorems.hex_c4.hex_bd.Thm_PositivityTheory_ThKEst_umgLin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution (h : GlobalTheory.Published.SiegelSetUnitary) (hB : ThetaBasic) (hO : PositivityTheory.ThKF.ArchOp) (hL : PositivityTheory.ThKF.ArchLie) :
    PositivityTheory.ThKEnd.Orth.SigRapid :=
  sigRapid_of hB umgLin_of epsOf_of (iUMG hB hO hL) (iInv_of hB) Sq.triplePair_holds (domWeil_of_U (domWeilU h)) (domSoU h)
    soFin_of (cuspRapid h)
end PositivityTheory.ThKEst
