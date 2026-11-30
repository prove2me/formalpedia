-- Prove2me | solution 1 for GlobalTheory.CM.Test.isHermitianForm_linear_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:37.526831+00:00
-- url     : https://prove2.me/submissions/6f53c9a6-7885-4e2a-8eb5-b30a39e58d13

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Theorems.hex_7e.hex_04.Thm_GlobalTheory_CM_Test_cm_generator_sq_quadratic_eq
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
namespace GlobalTheory.CM.Test
theorem _root_.solution (hh : IsKForm D ε h) (x y : D.La) : h (H.w0 • x) y = wK H * h x y := by
  apply Subtype.ext
  have hw : ((wK H : OK H) : 𝓞 E) = H.w0 := rfl
  have hw2 := cm_generator_sq_quadratic_eq H
  generalize (H.d + 1) / 4 = c at hw2
  have e1 : H.w0 • H.w0 • x = H.w0 • x - c • x := by
    rw [smul_smul, hw2, sub_smul, Nat.cast_smul_eq_nsmul]
  rw [Subalgebra.coe_mul, hh, hh, hw, e1]
  simp only [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul]
  push_cast
  linear_combination (-(((ε : ℤ) : 𝓞 E) * (D.EF x y : 𝓞 E))) * hw2
end GlobalTheory.CM.Test
