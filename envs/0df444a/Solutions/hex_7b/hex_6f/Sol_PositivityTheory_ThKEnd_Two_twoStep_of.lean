-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.twoStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:00:48.876071+00:00
-- url     : https://prove2.me/submissions/f608f502-e6d3-4cbc-b278-3b9d49f0bec0

import Definitions.hex_8b.hex_13.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SpanPairIff
import Definitions.hex_df.hex_4d.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_SigSplitOf
import Definitions.hex_83.hex_53.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ExistsAbsGt
import Definitions.hex_0f.hex_c7.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_TwoStepOf
import Theorems.hex_8f.hex_2c.Thm_P2M_PositivityTheory_ThKEnd_Two_twoStep_of__aa61ab2231d5
import Theorems.hex_ee.hex_fc.Thm_PositivityTheory_ThKEnd_Grp_ctBasic
import Theorems.hex_ac.hex_ce.Thm_PositivityTheory_ThKEnd_Two_sigMod_of
import Theorems.hex_22.hex_70.Thm_PositivityTheory_ThKEnd_Two_sigSplit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
open GlobalTheory.Doubling (absE)
open GlobalTheory.Eis.Conv (halfE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (hW : WeilConv) (hD : KDecay) (hS : SplitEx) (hP : Tow.PlaneSkew) (hI : Iwa) (hA : IAut) (hR : SigRe) : TwoStep :=
  twoStep_of' (sigMod_of hW hD) (sigSplit_of hS hP hI ctBasic hA hR) hI hA
end PositivityTheory.ThKEnd.Two
