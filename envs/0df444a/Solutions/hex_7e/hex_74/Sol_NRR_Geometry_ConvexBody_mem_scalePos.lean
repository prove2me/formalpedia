-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_scalePos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:09.297068+00:00
-- url     : https://prove2.me/submissions/643bf6f7-e373-43ad-921d-40346ea07145

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (x : E) :
    x ∈ (K.scalePos r hr : Set E) ↔ (r⁻¹) • x ∈ (K : Set E) := by
  rw [scalePos_carrier]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show r⁻¹ • r • y ∈ (K : Set E)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact hy
  · intro hx
    refine ⟨r⁻¹ • x, hx, ?_⟩
    show r • r⁻¹ • x = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
end NRR.Geometry.ConvexBody
