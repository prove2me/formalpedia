-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Orth.sigThConst_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:23:26.692484+00:00
-- url     : https://prove2.me/submissions/dadc1736-01d4-4dfc-b5ea-ac3217a8e644

import Definitions.hex_3d.hex_02.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_LocDecompOf
import Definitions.hex_14.hex_8e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstOf
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_56.hex_06.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConstFin
import Theorems.hex_91.hex_f7.Thm_PositivityTheory_ThKEnd_Orth_splitB
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_31.hex_41.Thm_PositivityTheory_KCo_dictionary_statement
import Theorems.hex_1b.hex_21.Thm_PositivityTheory_ThKEnd_Orth_locDecomp_of
import Theorems.hex_14.hex_e3.Thm_PositivityTheory_ThKEnd_Orth_pairLoc_of
import Theorems.hex_e6.hex_73.Thm_PositivityTheory_ThKEnd_Orth_sigThConst_of
import Theorems.hex_d5.hex_b7.Thm_PositivityTheory_ThKEnd_Orth_thAut_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst PositivityTheory.KCo
namespace PositivityTheory.ThKEnd.Orth
theorem _root_.solution (hB : ThetaBasic) (hG : GrpTop) (hE : EpsOf) (hV : FinVolU) (hP : TriplePair) (hK : KDecay) (hF : SoFin)
    (hU : PositivityTheory.ThKF.Unimod) (hS : PolSch) (hN : GoodNe) (hC : ConstOfGood) (hL : LocDist)
    (h1 : KReal) (h2 : KFin) (h3 : KCoinv) : SigThConst :=
  sigThConst_of hP hN hC (locDecomp_of hB hE hU hP hK hF hS dictionary_statement hN h1 h2 h3) (pairLoc_of hB hE hV hU hL splitB) (thAut_of hB hG hE hV)
end PositivityTheory.ThKEnd.Orth
