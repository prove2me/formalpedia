-- Prove2me | solution 1 for GlobalTheory.CM.Test.isKForm_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:55:01.094887+00:00
-- url     : https://prove2.me/submissions/dbc095dd-d871-438b-b7bd-82cc48439821

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Theorems.hex_b7.hex_fd.Thm_GlobalTheory_CM_Test_cmHost_bar_halfIntegerGenerator
import Theorems.hex_c1.hex_f8.Thm_GlobalTheory_CM_Test_ef_swap
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
theorem _root_.solution (hh : IsKForm D ε h) (x y : D.La) : (h y x : 𝓞 E) = H.bar (h x y) := by
  have a1 : D.EF x (H.w0 • y) = D.EF x y - D.EF (H.w0 • x) y := by
    have e := D.adj (1 - H.w0) x y
    simp only [map_sub, map_one, cmHost_bar_halfIntegerGenerator, sub_sub_cancel, sub_smul, one_smul, LinearMap.sub_apply] at e
    exact e.symm
  rw [hh, hh, ef_swap D x y, ef_swap D x (H.w0 • y), a1]
  simp only [map_add, map_mul, map_intCast, cmHost_bar_halfIntegerGenerator]
  push_cast
  ring
end GlobalTheory.CM.Test
