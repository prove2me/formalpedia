-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_lipschitz_with_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:02:52.905057+00:00
-- url     : https://prove2.me/submissions/fce2dc44-0de3-41e1-afce-835906cc39a7

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Theorems.hex_37.hex_3f.Thm_NRR_Geometry_ConvexBody_supportFunction_add_direction_le
import Theorems.hex_60.hex_63.Thm_NRR_Geometry_ConvexBody_supportFunction_le_radius


set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) {R : ℝ}
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) :
    ∀ u v : E,
      |supportFunction K u - supportFunction K v| ≤ R * ‖u - v‖ := by
  intro u v
  have hle : ∀ a b : E, supportFunction K a - supportFunction K b ≤ R * ‖a - b‖ := by
    intro a b
    have h1 : supportFunction K a ≤ supportFunction K b + supportFunction K (a - b) := by
      have h := K.supportFunction_add_direction_le b (a - b)
      rwa [show b + (a - b) = a from by abel] at h
    have h2 : supportFunction K (a - b) ≤ R * ‖a - b‖ :=
      K.supportFunction_le_radius hR (a - b)
    linarith
  rw [abs_sub_le_iff]
  constructor
  · exact hle u v
  · have := hle v u
    rw [show ‖v - u‖ = ‖u - v‖ from by rw [norm_sub_rev]] at this
    exact this
end NRR.Geometry.ConvexBody
