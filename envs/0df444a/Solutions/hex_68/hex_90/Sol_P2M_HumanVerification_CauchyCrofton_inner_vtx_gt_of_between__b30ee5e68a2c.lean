-- Prove2me | solution 1 for P2M_HumanVerification_CauchyCrofton_inner_vtx_gt_of_between__b30ee5e68a2c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:36:01.006379+00:00
-- url     : https://prove2.me/submissions/da3519aa-2823-4b27-815c-d73b3a4292c3

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_a0.hex_89.Thm_HumanVerification_CauchyCrofton_radPt_mem
import Theorems.hex_28.hex_e9.Thm_HumanVerification_CauchyCrofton_rad_pos
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_ce.hex_1b.Thm_P2M_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking__7ebdec286637


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2))
    {n : Point2} {s : ℝ} (hs : 0 < s) {j i k : ℤ} (hji : j < i) (hik : i < k)
    (hspread : A.θ k - A.θ j ≤ Real.pi)
    (hj : s < (inner ℝ (vtx K A j) n : ℝ)) (hk : s ≤ (inner ℝ (vtx K A k) n : ℝ)) :
    s < (inner ℝ (vtx K A i) n : ℝ) :=
  lt_inner_radPt_of_blocking' (A.strictMono hji) (A.strictMono hik) hspread
    (rad_pos h0 _) (rad_pos h0 _) (radPt_mem (interior_subset h0) _)
    (radPt_mem (interior_subset h0) _) hs hj hk
end HumanVerification.CauchyCrofton
