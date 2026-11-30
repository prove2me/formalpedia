-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.transform_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:07.164899+00:00
-- url     : https://prove2.me/submissions/9a57a9ef-9ad0-4d9c-a40d-10afde361c52

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.abs_char

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution (m : Pattern → ℝ) :
    transform m ∅ = ∑ s : Pattern, m s := by
  simp [transform, char]
end SoberonConvexBody.Walsh4
