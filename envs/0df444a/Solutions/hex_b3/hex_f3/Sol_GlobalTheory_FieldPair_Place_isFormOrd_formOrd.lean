-- Prove2me | solution 1 for GlobalTheory.FieldPair.Place.isFormOrd_formOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:13:02.004973+00:00
-- url     : https://prove2.me/submissions/21dd2a79-0f15-4fed-b943-f179776aa488

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_09.hex_e2.Thm_GlobalTheory_FieldPair_Place_isFreeGen_toRat
import Theorems.hex_fe.hex_4c.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_formOrd_eq
import Theorems.hex_c1.hex_57.Thm_GlobalTheory_FieldPair_Place_exists_isFreeGen
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_TopForm_exists_isFreeGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
open GlobalTheory.FieldPair.Place
variable {c : k →+* K} (E : Place c) {n : ℕ}
namespace GlobalTheory.FieldPair.Place
theorem _root_.solution [PerfectField k] {x : Fin n → K} (hx : TrBasis c x) {η : Forms c n}
    (hη : η ≠ 0) : E.IsFormOrd η (E.formOrd η) := by
  obtain ⟨ω, hω⟩ := E.exists_isFreeGen hx
  obtain ⟨f, rfl⟩ := (E.isFreeGen_toRat hω).2 η
  have hf : f ≠ 0 := fun h => hη (by rw [h]; exact zero_smul _ _)
  have h : E.IsFormOrd (f • E.toRat n ω) _ := ⟨ω, hω, Units.mk0 f hf, rfl, rfl⟩
  exact h.formOrd_eq.symm ▸ h
end GlobalTheory.FieldPair.Place
