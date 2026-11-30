-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.vtx_periodic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:55.047196+00:00
-- url     : https://prove2.me/submissions/f899603b-cadd-4390-a768-244a7daa616a

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_1a.hex_ac.Thm_HumanVerification_CauchyCrofton_radPt_periodic


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (j : ℤ) : vtx K A (j + A.m) = vtx K A j := by
  rw [vtx, vtx, A.period j, radPt_periodic]
end HumanVerification.CauchyCrofton
