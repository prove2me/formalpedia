-- Prove2me | solution 2 for GlobalTheory.TraitPlace.mem_of_forall_prime
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:41:15.110029+00:00
-- url     : https://prove2.me/submissions/d259f551-d683-4cde-bb9b-7f2a32062207

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_bd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionEmbedding
import Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLocalFiniteExtension
import Theorems.hex_e6.hex_e7.Thm_GlobalTheory_ShortValueCompare_mem_of_forall_prime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.TraitPlace
theorem _root_.solution {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (O : ValuationSubring F) (h : ∀ p : ℕ, p.Prime → (p : F) ∉ O.nonunits) (x : F) : x ∈ O := by
  have hp1 : ∀ p : ℕ, p.Prime → O.valuation (p : F) = 1 := by
    intro p hp
    have h1 : O.valuation (p : F) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O p)
    have h2 := h p hp
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at h2
    exact le_antisymm h1 h2
  have hn1 : ∀ m : ℕ, m ≠ 0 → O.valuation (m : F) = 1 := by
    intro m
    induction m using Nat.recOnMul with
    | zero => intro hm; exact absurd rfl hm
    | one => intro _; simp
    | prime p hpp => intro _; exact hp1 p hpp
    | mul a b iha ihb =>
      intro hm
      have ha : a ≠ 0 := by rintro rfl; simp at hm
      have hb : b ≠ 0 := by rintro rfl; simp at hm
      push_cast
      rw [map_mul, iha ha, ihb hb, _root_.one_mul]
  have hq : ∀ q : ℚ, algebraMap ℚ F q ∈ O := by
    intro q
    rw [← O.valuation_le_one_iff, eq_ratCast, Rat.cast_def, map_div₀, hn1 _ q.den_ne_zero, div_one]
    exact (O.valuation_le_one_iff _).2 (intCast_mem O q.num)
  have hx : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  obtain ⟨p, hpm, hpx⟩ := hx
  let φ : ℚ →+* O := (algebraMap ℚ F).codRestrict O hq
  have hcomp : (algebraMap O F).comp φ = algebraMap ℚ F := RingHom.ext fun q => rfl
  have hint : IsIntegral O x := ⟨p.map φ, hpm.map φ, by rw [Polynomial.eval₂_map, hcomp]; exact hpx⟩
  have hI : Valuation.Integers O.valuation O :=
    { hom_inj := Subtype.val_injective
      map_le_one := fun a => (O.valuation_le_one_iff _).2 a.2
      exists_of_le_one := fun r hr => ⟨⟨r, (O.valuation_le_one_iff r).1 hr⟩, rfl⟩ }
  exact (O.valuation_le_one_iff x).1 (hI.mem_of_integral hint)
