-- Prove2me | solution 1 for GlobalTheory.ConeSch.integral_curryLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:40:21.67006+00:00
-- url     : https://prove2.me/submissions/bc237b0f-2f97-44b0-8bcd-e9c49d322095

import Mathlib
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzIteratedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ConeSch
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ConeSch
theorem _root_.solution {α : Type} [MeasurableSpace α] (ν : Measure α) {n : ℕ}
    (F : α → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) :
    ∫ a, (F a).curryLeft ∂ν = (∫ a, F a ∂ν).curryLeft :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ).toLinearIsometry.integral_comp_comm F
end GlobalTheory.ConeSch
