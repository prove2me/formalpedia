-- Prove2me | solution 2 for GlobalTheory.Vert.VertDiv.Extends.cls_eq_ofEff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:32.687907+00:00
-- url     : https://prove2.me/submissions/e83c6faf-958d-4f8b-a4dc-bdb2f9eceb0c

import Mathlib
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_74.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsRetractTensorTriple
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Theorems.hex_cb.hex_b9.Thm_GlobalTheory_Vert_Model_div_of_isUnit
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_Vert_VertDiv_IsSum_cls_eq
import Theorems.hex_a4.hex_ee.Thm_GlobalTheory_Vert_VertDiv_Extends_cls_eq
import Theorems.hex_32.hex_35.Thm_GlobalTheory_Vert_VertDiv_IsIsom_cls_eq
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory GlobalTheory.Vert
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
attribute [instance] _root_.GlobalTheory.Vert.Model.isIntegral _root_.GlobalTheory.Vert.Model.flat
open GlobalTheory.Vert.VertDiv
open Model
variable {O} {Z : Model O} (P P' P'' : VertDiv Z)
variable {P P' P''} {g g' g'' : O} {s : P.M.Sec} {s' : P'.M.Sec} {s'' : P''.M.Sec}
namespace GlobalTheory.Vert.VertDiv
namespace Extends
theorem _root_.solution (h : P.Extends 1 s) : P.cls = Model.ofEff (h.eff one_ne_zero) := by
  rw [h.cls_eq one_ne_zero, Z.div_of_isUnit isUnit_one, sub_zero]
end Extends
end GlobalTheory.Vert.VertDiv
