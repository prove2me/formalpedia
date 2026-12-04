-- Prove2me | solution 1 for P2M_PositivityTheory_ThKG_endB__of_09705731da5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:59:37.712243+00:00
-- url     : https://prove2.me/submissions/e4ae0f6d-61c4-4b9a-bf64-659a1e5153d0

import Definitions.hex_6b.hex_b7.Def_Development_WeilBound_ThetaLifts_CTKernel
import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.ThKG
theorem _root_.solution (h : EndB) : EndB' := fun F E _ _ _ _ _ σ B a a' G X om om' R Rf m q _ =>
  h F E σ B a a' G X om om' R Rf m q
end PositivityTheory.ThKG
