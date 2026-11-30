-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.cauchyCroftonStatement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:42:39.385635+00:00
-- url     : https://prove2.me/submissions/d08c9140-93b3-4a1e-85df-e39c974f4fbb

import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Definitions.hex_4f.hex_03.Def_HumanVerification_CauchyCroftonStatement
import Definitions.hex_14.hex_29.Def_HumanVerification_CauchyCrofton_Theorem
import Theorems.hex_79.hex_e7.Thm_HumanVerification_CauchyCrofton_hausdorffPerimeter_eq_cauchyPerimeter

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution : HumanVerification.CauchyCroftonStatement := by
  intro K
  exact hausdorffPerimeter_eq_cauchyPerimeter K
end HumanVerification.CauchyCrofton
