-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.ord_place
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:17.29268+00:00
-- url     : https://prove2.me/submissions/7f86a5fd-5c77-47e3-b72b-b2baaa46eee3

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_91.hex_14.Thm_GlobalTheory_FieldPair_Place_ord_eq_zero
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_FieldPair_Place_ord_inv
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_FieldPair_Place_ord_irreducible
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_a3.hex_65.Thm_GlobalTheory_FieldPair_Place_ord_pow
import Theorems.hex_08.hex_c6.Thm_GlobalTheory_FieldPair_RingEquivTransport_ringEquiv_apply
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
theorem solution (E : Place c) (f : K) : (place e he E).ord (e f) = E.ord f := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible E.ring
  have ht' : Irreducible (ringEquiv e E.ring t) := (MulEquiv.irreducible_iff (ringEquiv e E.ring)).2 ht
  have ht0 : ((t : E.ring) : K) ≠ 0 := fun h => ht.ne_zero (Subtype.ext h)
  have key : ∀ a : E.ring, a ≠ 0 → (place e he E).ord (e a) = E.ord a := by
    intro a ha
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht
    have hu0 : ((u : E.ring) : K) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
    have h1 : (place e he E).ord (e ((u : E.ring) : K)) = 0 := by
      rw [← ringEquiv_apply e E.ring (u : E.ring)]
      exact Place.ord_eq_zero (place e he E) (u.isUnit.map (ringEquiv e E.ring))
    have h2 : (place e he E).ord (e ((t : E.ring) : K)) = 1 := by
      rw [← ringEquiv_apply e E.ring t]
      exact Place.ord_irreducible (place e he E) ht'
    have hu0' : e ((u : E.ring) : K) ≠ 0 := (map_ne_zero e).2 hu0
    have ht0' : e ((t : E.ring) : K) ≠ 0 := (map_ne_zero e).2 ht0
    push_cast
    rw [map_mul, map_pow, E.ord_mul hu0 (pow_ne_zero _ ht0), E.ord_pow, E.ord_eq_zero u.isUnit,
      E.ord_irreducible ht, Place.ord_mul _ hu0' (pow_ne_zero _ ht0'), Place.ord_pow, h1, h2]
  by_cases hf : f = 0
  · subst hf
    simp [Place.ord]
  rcases E.ring.mem_or_inv_mem f with h | h
  · exact key ⟨f, h⟩ fun h0 => hf (congrArg Subtype.val h0)
  · have := key ⟨f⁻¹, h⟩ fun h0 => hf (inv_eq_zero.1 (congrArg Subtype.val h0))
    rw [← inv_inv f, map_inv₀, Place.ord_inv, Place.ord_inv, this]
