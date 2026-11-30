-- Prove2me | solution 1 for GlobalTheory.CM.Test.cmHost_bar_halfIntegerGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:16:32.58946+00:00
-- url     : https://prove2.me/submissions/4f39e621-6be9-48db-ac9e-e5232f58f576

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Theorems.hex_fd.hex_6c.Thm_GlobalTheory_CM_Test_bar_rt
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
namespace GlobalTheory.CM.Test
theorem _root_.solution (H : Host E) : H.bar H.w0 = 1 - H.w0 := by
  have h := congrArg H.bar H.two_weight_eq_one_add_root
  simp only [map_mul, map_add, map_one, map_ofNat, bar_rt] at h
  have h2 : (2 : 𝓞 E) * (H.bar H.w0 - (1 - H.w0)) = 0 := by
    linear_combination h + H.two_weight_eq_one_add_root
  have h20 : (2 : 𝓞 E) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp h2 with h' | h'
  · exact absurd h' h20
  · linear_combination h'
end GlobalTheory.CM.Test
