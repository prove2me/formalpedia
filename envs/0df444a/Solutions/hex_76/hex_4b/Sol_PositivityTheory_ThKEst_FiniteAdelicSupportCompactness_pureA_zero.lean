-- Prove2me | solution 1 for PositivityTheory.ThKEst.FiniteAdelicSupportCompactness.pureA_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:07:27.376061+00:00
-- url     : https://prove2.me/submissions/73c76323-73dc-4700-bd07-7c6b4cba614a

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_e3.hex_65.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IsCompactIntV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
theorem _root_.solution (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (g : (κ → Af F) → ℂ) (y : κ → Af F) :
    pureA F f g (finPt y) = f 0 * g y := by
  have e : (fun _ : κ => InfiniteAdeleRing.ringEquiv_mixedSpace F 0) = 0 := funext fun _ => map_zero _
  exact congrArg (fun z => f z * g y) e
end PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
