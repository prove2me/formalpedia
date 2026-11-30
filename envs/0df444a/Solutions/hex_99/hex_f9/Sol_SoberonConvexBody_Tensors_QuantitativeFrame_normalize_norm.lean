-- Prove2me | solution 1 for SoberonConvexBody.Tensors.QuantitativeFrame.normalize_norm
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:32.033491+00:00
-- url     : https://prove2.me/submissions/83cc15d0-3be6-4bf3-b5d8-b2d44a01fb5d

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (v : E4) (hv : v ≠ 0) : norm (normalize v) = 1  := by
  unfold SoberonConvexBody.Tensors.QuantitativeFrame.normalize
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)

