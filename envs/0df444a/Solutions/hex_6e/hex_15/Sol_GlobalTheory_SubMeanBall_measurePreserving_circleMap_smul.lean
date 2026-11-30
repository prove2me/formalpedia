-- Prove2me | solution 1 for GlobalTheory.SubMeanBall.measurePreserving_circleMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:08.002056+00:00
-- url     : https://prove2.me/submissions/438d2995-c9e7-436e-9622-e0ba83d79999

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SubMeanBall
namespace GlobalTheory.SubMeanBall
theorem _root_.solution (g : ℕ) (θ : ℝ) :
    MeasurePreserving (fun w : Fin g → ℂ => circleMap 0 1 θ • w) := by
  have hc : (Circle.exp θ : ℂ) = circleMap 0 1 θ := by simp [circleMap, Circle.coe_exp]
  have h1 : MeasurePreserving (fun z : ℂ => circleMap 0 1 θ * z) := by
    have h := (rotation (Circle.exp θ)).measurePreserving
    have e : (⇑(rotation (Circle.exp θ)) : ℂ → ℂ) = fun z => circleMap 0 1 θ * z := by
      funext z; rw [rotation_apply, hc]
    rw [e] at h
    exact h
  exact volume_preserving_pi (fun _ => h1)
end GlobalTheory.SubMeanBall
