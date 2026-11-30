-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.polygon_hPerimeter_eq_cPerimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:57:00.555481+00:00
-- url     : https://prove2.me/submissions/f53f364c-35cd-479c-adb5-f473ad44a780

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_95.hex_ae.Thm_HumanVerification_CauchyCrofton_cPerimeter_polyBody
import Theorems.hex_04.hex_e8.Thm_HumanVerification_CauchyCrofton_hPerimeter_polyBody


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    hPerimeter (polyBody K A h0) = cPerimeter (polyBody K A h0) := by
  rw [hPerimeter_polyBody h0, cPerimeter_polyBody h0]
end HumanVerification.CauchyCrofton
