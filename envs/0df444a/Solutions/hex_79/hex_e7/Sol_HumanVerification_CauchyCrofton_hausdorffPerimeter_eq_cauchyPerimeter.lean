-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.hausdorffPerimeter_eq_cauchyPerimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:41:46.34614+00:00
-- url     : https://prove2.me/submissions/d041b744-48aa-4804-98fc-40f73d430ccf

import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Definitions.hex_4f.hex_03.Def_HumanVerification_CauchyCroftonStatement
import Definitions.hex_14.hex_29.Def_HumanVerification_CauchyCrofton_Theorem
import Theorems.hex_cc.hex_6f.Thm_HumanVerification_CauchyCrofton_hPerimeter_eq_cPerimeter

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : NRR.Geometry.ConvexBody Point2) :
    (μH[1] : Measure Point2) (frontier (K : Set Point2))
      = ENNReal.ofReal (NRR.Geometry.ConvexBody.perimeter K) :=
  hPerimeter_eq_cPerimeter K
end HumanVerification.CauchyCrofton
