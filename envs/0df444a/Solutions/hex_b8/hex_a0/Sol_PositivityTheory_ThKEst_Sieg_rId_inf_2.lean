-- Prove2me | solution 2 for PositivityTheory.ThKEst.Sieg.rId_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:44:46.55563+00:00
-- url     : https://prove2.me/submissions/bb5045e0-8d73-4ea8-bd29-84a41a9098ed

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Theorems.hex_4a.hex_2a.Thm_PositivityTheory_ThKEst_Sieg_realAd_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst.Sieg
theorem _root_.solution [IsTotallyReal F] (w : InfinitePlace F) (t : ℝ) :
    InfinitePlace.Completion.extensionEmbedding w ((rId F t).1 w) = Real.exp t := by
  change InfinitePlace.Completion.extensionEmbedding w (1 + (realAd F (Real.exp t - 1)).1 w) = _
  rw [map_add, map_one, realAd_inf]
  push_cast
  ring
end PositivityTheory.ThKEst.Sieg
