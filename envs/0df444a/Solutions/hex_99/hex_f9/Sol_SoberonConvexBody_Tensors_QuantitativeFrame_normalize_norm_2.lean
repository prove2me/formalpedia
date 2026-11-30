-- Prove2me | solution 2 for SoberonConvexBody.Tensors.QuantitativeFrame.normalize_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:06.549476+00:00
-- url     : https://prove2.me/submissions/f581bdb8-47fc-47b3-a589-493f57b84b63

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
namespace SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (v : E4) (hv : v ≠ 0) : norm (normalize v) = 1 := by
  have hn : norm v ≠ 0 := norm_ne_zero_iff.mpr hv
  simp [normalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v), hn]
end SoberonConvexBody.Tensors.QuantitativeFrame
