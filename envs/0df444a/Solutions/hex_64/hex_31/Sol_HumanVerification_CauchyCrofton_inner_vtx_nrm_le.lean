-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.inner_vtx_nrm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:46:21.948277+00:00
-- url     : https://prove2.me/submissions/e39735c5-7baf-4d2b-97e9-9e19f6fb8d7e

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_ce.hex_41.Thm_HumanVerification_CauchyCrofton_inner_vtx_le_of_consecutive_eq

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (j k : ℤ) :
    (inner ℝ (vtx K A k) (nrm K A j) : ℝ) ≤ dd K A j :=
  inner_vtx_le_of_consecutive_eq h0 (dd_pos h0 j) (inner_vtx_nrm_left j)
    (inner_vtx_nrm_right j) k
end HumanVerification.CauchyCrofton
