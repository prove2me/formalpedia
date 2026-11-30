-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.exists_angle_of_mem_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:53.863756+00:00
-- url     : https://prove2.me/submissions/0de8e056-8aff-4af8-b91f-d784d87bbc5d

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_e7.hex_32.Thm_HumanVerification_CauchyCrofton_ne_zero_of_mem_edge
import Theorems.hex_75.hex_7f.Thm_HumanVerification_CauchyCrofton_exists_angle_mem_Icc_of_nonneg_combination
import Theorems.hex_fa.hex_80.Thm_HumanVerification_CauchyCrofton_radPt_eq
import Theorems.hex_28.hex_e9.Thm_HumanVerification_CauchyCrofton_rad_pos


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {j : ℤ} {x : Point2} (hx : x ∈ edge K A j) :
    ∃ t, A.θ j ≤ t ∧ t ≤ A.θ (j + 1) ∧ x = ‖x‖ • circleVec t := by
  obtain ⟨a, b, ha, hb, hab, hxeq⟩ := hx
  have hxne : x ≠ 0 := ne_zero_of_mem_edge h0 ⟨a, b, ha, hb, hab, hxeq⟩
  have hr1 : 0 < rad K (A.θ j) := rad_pos h0 _
  have hr2 : 0 < rad K (A.θ (j + 1)) := rad_pos h0 _
  have hxcomb : x = (a * rad K (A.θ j)) • circleVec (A.θ j)
      + (b * rad K (A.θ (j + 1))) • circleVec (A.θ (j + 1)) := by
    rw [← hxeq, vtx, vtx, radPt_eq, radPt_eq, smul_smul, smul_smul]
  have hne : (a * rad K (A.θ j)) • circleVec (A.θ j)
      + (b * rad K (A.θ (j + 1))) • circleVec (A.θ (j + 1)) ≠ 0 := by
    rw [← hxcomb]; exact hxne
  obtain ⟨t, htmem, hteq⟩ := exists_angle_mem_Icc_of_nonneg_combination
    (A.strictMono (by omega : j < j + 1)) (by linarith [A.gap_lt j, Real.pi_pos])
    (mul_nonneg ha hr1.le) (mul_nonneg hb hr2.le) hne
  refine ⟨t, htmem.1, htmem.2, ?_⟩
  rw [hxcomb] at *
  exact hteq
end HumanVerification.CauchyCrofton
