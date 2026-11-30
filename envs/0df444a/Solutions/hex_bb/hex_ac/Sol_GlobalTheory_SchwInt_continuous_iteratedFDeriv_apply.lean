-- Prove2me | solution 1 for GlobalTheory.SchwInt.continuous_iteratedFDeriv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:21.764328+00:00
-- url     : https://prove2.me/submissions/3bfdc573-45e3-4ece-9ecf-fe3dc6a15c71

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwInt
namespace GlobalTheory.SchwInt
theorem _root_.solution {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] {G : P → SchwartzMap V ℂ} (hG : Continuous G) (n : ℕ) (x : V) :
    Continuous fun p => iteratedFDeriv ℝ n (G p) x :=
  (iterEvalCLM n x).continuous.comp hG
end GlobalTheory.SchwInt
