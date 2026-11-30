-- Prove2me | solution 1 for LinearIsometryEquiv.coe_coe_eq_coe
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:16:40.220773+00:00
-- url     : https://prove2.me/submissions/27141e92-d533-4c1d-bf16-23b65cb68d4f

import Mathlib

open scoped InnerProductSpace

set_option autoImplicit false

@[simp]
theorem solution {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F] (f : E ≃ₗᵢ[𝕜] F) :
    ⇑f.toLinearIsometry.toContinuousLinearMap = ⇑f := by
  rfl
