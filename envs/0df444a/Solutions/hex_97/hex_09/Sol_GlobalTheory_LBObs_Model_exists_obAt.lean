-- Prove2me | solution 1 for GlobalTheory.LBObs.Model.exists_obAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:06.207312+00:00
-- url     : https://prove2.me/submissions/7a2ffeae-01a1-45ab-b806-5a5e9bc808c9

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_LBObs_Model_exists_isObU
import Theorems.hex_6c.hex_8b.Thm_GlobalTheory_LBObs_Model_isCoc_of_isFrame
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_LBObs_Model_isFrame_ch
import Theorems.hex_0f.hex_0f.Thm_GlobalTheory_Obs_ofSys_isFun
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
variable {X : Scheme.{0}} {C : Type} [Category.{0} C]
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable {s₀ : X ⟶ Sp R₀}
namespace GlobalTheory.LBObs.Model
theorem _root_.solution (hI : I ^ 2 = 0) (hs : Function.Surjective π) (S : Sys I π s₀) (α : Aug I π R₁) {L : LB X}
    (hL : L.IsLB) : ∃ d, ObAt S α L (chG L) d := by
  obtain ⟨d, hd⟩ := exists_isObU hI hs ((ofSys S).restrict (chG L)) ((ofSys_isFun S).restrict _) α
    (u := fun T T' a ↦ res (le_inf T'.2 ((opOf_le (chG L) a).trans T.2)) (L.g T'.1.2 T.1.2))
    fun T T' T'' a b ↦ congrArg Units.val (isCoc_of_isFrame hL (isFrame_ch hL) a b)
  exact ⟨d, _, isFrame_ch hL, hd⟩
end GlobalTheory.LBObs.Model
