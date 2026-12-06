-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.disc_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:44:52.582488+00:00
-- url     : https://prove2.me/submissions/522d5a0a-a4a1-474e-a7f9-2df13cdc4831

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_fe.hex_4c.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_formOrd_eq
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_FieldPair_RingEquivTransport_formMap_bijective
import Theorems.hex_e4.hex_82.Thm_GlobalTheory_FieldPair_RingEquivTransport_formMap_symm_formMap
import Theorems.hex_98.hex_a2.Thm_GlobalTheory_FieldPair_RingEquivTransport_isFreeGen_map
import Theorems.hex_db.hex_ed.Thm_GlobalTheory_FieldPair_RingEquivTransport_ordQ_place
import Theorems.hex_47.hex_8e.Thm_GlobalTheory_FieldPair_RingEquivTransport_ord_place
import Theorems.hex_38.hex_d2.Thm_GlobalTheory_FieldPair_RingEquivTransport_place_symm_place
import Theorems.hex_80.hex_65.Thm_GlobalTheory_FieldPair_RingEquivTransport_toRat_place
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
end GlobalTheory.FieldPair.RingEquivTransport
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
theorem isFormOrd_place {E : Place c} {n : ℕ} {η : Forms c n} {a : ℤ} (h : E.IsFormOrd η a) :
    (place e he E).IsFormOrd (TopForm.formMap n e.toRingHom (RingHom.ext he) η) a := by
  obtain ⟨ω, hω, f, rfl, hf⟩ := h
  refine ⟨TopForm.formMap n (ringEquiv e E.ring).toRingHom (constHom e he E) ω,
    isFreeGen_map (ringEquiv e E.ring).bijective _ (formMap_bijective _ _ n) hω,
    Units.map e.toMonoidHom f, ?_, (ord_place e he E f).trans hf⟩
  rw [map_smulₛₗ, toRat_place]
  rfl
end GlobalTheory.FieldPair.RingEquivTransport
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
end GlobalTheory.FieldPair.RingEquivTransport
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldPair.RingEquivTransport
variable {k K K' : Type} [Field k] [Field K] [Field K']
variable {c : k →+* K} {c' : k →+* K'} (e : K ≃+* K') (he : ∀ a, e (c a) = c' a)
theorem formOrd_place (E : Place c) {n : ℕ} (η : Forms c n) :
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
end
end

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
theorem solution (E : Place c) {n : ℕ} (η : Forms c n) (φ : K →₀ ℚ) :
    (place e he E).disc (TopForm.formMap n e.toRingHom (RingHom.ext he) η) (Finsupp.mapDomain e φ) =
      E.disc η φ := by
  rw [Place.disc, Place.disc, formOrd_place, ordQ_place]
