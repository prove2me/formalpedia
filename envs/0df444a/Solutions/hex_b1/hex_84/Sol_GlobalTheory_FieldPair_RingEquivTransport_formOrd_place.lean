-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.formOrd_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:55.559065+00:00
-- url     : https://prove2.me/submissions/5a3d218c-865b-443d-b6b7-26b28464c870

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_e4.hex_82.Thm_GlobalTheory_FieldPair_RingEquivTransport_formMap_symm_formMap
import Theorems.hex_38.hex_d2.Thm_GlobalTheory_FieldPair_RingEquivTransport_place_symm_place
import Theorems.hex_ec.hex_33.Thm_GlobalTheory_FieldPair_RingEquivTransport_isFormOrd_place
import Theorems.hex_fe.hex_4c.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_formOrd_eq
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
namespace GlobalTheory.FieldPair.RingEquivTransport
theorem _root_.solution (E : Place c) {n : ℕ} (η : Forms c n) :
    (place e he E).formOrd (TopForm.formMap n e.toRingHom (RingHom.ext he) η) = E.formOrd η := by
  by_cases h : ∃ a, E.IsFormOrd η a
  · obtain ⟨a, ha⟩ := h
    rw [ha.formOrd_eq, (isFormOrd_place e he ha).formOrd_eq]
  · have h' : ¬ ∃ a, (place e he E).IsFormOrd (TopForm.formMap n e.toRingHom (RingHom.ext he) η) a := by
      rintro ⟨a, ha⟩
      have := isFormOrd_place e.symm (symm_apply e he) ha
      rw [place_symm_place, formMap_symm_formMap e] at this
      exact h ⟨a, this⟩
    rw [Place.formOrd, Place.formOrd, dif_neg h, dif_neg h']
end GlobalTheory.FieldPair.RingEquivTransport
