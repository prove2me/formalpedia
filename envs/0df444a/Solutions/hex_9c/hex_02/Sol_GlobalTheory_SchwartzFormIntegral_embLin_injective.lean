-- Prove2me | solution 1 for GlobalTheory.SchwartzFormIntegral.embLin_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:02.508447+00:00
-- url     : https://prove2.me/submissions/3becfb74-ea34-43e9-b754-f19890d0c478

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace GlobalTheory.SchwartzFormIntegral
theorem _root_.solution (N : ℕ) : Function.Injective (embLin (D := D) N) := by
  rw [injective_iff_map_eq_zero]
  intro φ h
  ext x
  have h1 : weightedDeriv 0 0 φ = 0 := congrFun (congrFun h 0) 0
  have h2 := congrArg (fun g => g x (fun _ => x)) h1
  simpa [weightedDeriv_apply] using h2
end GlobalTheory.SchwartzFormIntegral
