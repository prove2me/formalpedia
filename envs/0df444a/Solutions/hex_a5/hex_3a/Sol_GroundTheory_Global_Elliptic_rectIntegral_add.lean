-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.rectIntegral_add
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T16:43:43.680954+00:00
-- url     : https://prove2.me/submissions/51844ea4-d86a-4a4f-9839-b2128710fa90

import Mathlib
import Definitions.hex_1e.hex_a7.Def_GroundTheory_GlobalFields_ComplexMultiplication_RectangleIntegral
import Theorems.hex_11.hex_cb.Thm_GroundTheory_Global_Elliptic_intervalIntegrable_bottom
import Theorems.hex_95.hex_72.Thm_GroundTheory_Global_Elliptic_intervalIntegrable_top
import Theorems.hex_97.hex_60.Thm_GroundTheory_Global_Elliptic_intervalIntegrable_right
import Theorems.hex_0c.hex_17.Thm_GroundTheory_Global_Elliptic_intervalIntegrable_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set Real MeasureTheory Filter Topology intervalIntegral
open scoped Interval
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {z w : ℂ} {f g : ℂ → E}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (hf : ContinuousOn f (rectBoundary z w))
    (hg : ContinuousOn g (rectBoundary z w)) :
    rectIntegral (fun u ↦ f u + g u) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (intervalIntegrable_bottom hf) (intervalIntegrable_bottom hg),
    integral_add (intervalIntegrable_top hf) (intervalIntegrable_top hg),
    integral_add (intervalIntegrable_right hf) (intervalIntegrable_right hg),
    integral_add (intervalIntegrable_left hf) (intervalIntegrable_left hg)]
  simp only [smul_add]
  abel
end GroundTheory.Global.Elliptic
