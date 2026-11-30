-- Prove2me | solution 1 for GlobalTheory.SchwInt.iterEvalCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:06:10.701953+00:00
-- url     : https://prove2.me/submissions/a3049c9b-2b4d-4661-bb82-13d4d7ae06e4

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
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (x : V)
    (f : SchwartzMap V ℂ) : iterEvalCLM n x f = iteratedFDeriv ℝ n f x := rfl
end GlobalTheory.SchwInt
