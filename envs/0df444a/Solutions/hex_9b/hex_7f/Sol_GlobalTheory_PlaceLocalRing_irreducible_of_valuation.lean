-- Prove2me | solution 1 for GlobalTheory.PlaceLocalRing.irreducible_of_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:10.830936+00:00
-- url     : https://prove2.me/submissions/cab3ad83-6b62-4fb9-80af-6ed97ef25ecb

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_09.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvr
import Theorems.hex_53.hex_69.Thm_GlobalTheory_PlaceLocalRing_exists_unit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.PlaceLocalRing
variable {K : Type} [Field K] [NumberField K] {la : HeightOneSpectrum (𝓞 K)} {O : Type} [CommRing O] {β : O →+* K}
namespace GlobalTheory.PlaceLocalRing
theorem _root_.solution (hinj : Function.Injective β)
    (hr : ∀ x : K, x ∈ Set.range β ↔ la.valuation K x ≤ 1)
    {π : O} (hp : la.valuation K (β π) = WithZero.exp (-1 : ℤ)) : Irreducible π := by
  have hle : ∀ a : O, la.valuation K (β a) ≤ 1 := fun a => (hr _).1 ⟨a, rfl⟩
  have hun : ∀ a : O, la.valuation K (β a) = 1 → IsUnit a := fun a ha => by
    obtain ⟨u, hu⟩ := exists_unit hinj hr ha
    exact hinj hu ▸ u.isUnit
  refine ⟨fun h => ?_, fun a c h => ?_⟩
  · obtain ⟨c, hc⟩ := h.exists_right_inv
    have h1 : la.valuation K (β π) * la.valuation K (β c) = 1 := by
      rw [← map_mul, ← map_mul, hc, map_one, map_one]
    have h2 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
      calc (1 : WithZero (Multiplicative ℤ)) = _ := h1.symm
        _ ≤ la.valuation K (β π) * 1 := by gcongr; exact hle c
        _ = _ := by rw [mul_one, hp]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h2
    omega
  · rw [h, map_mul, map_mul] at hp
    have h0 := mul_ne_zero_iff.1 (hp.trans_ne WithZero.exp_ne_zero)
    have ha := hle a
    have hc := hle c
    rw [← WithZero.exp_log h0.1, ← WithZero.exp_zero, WithZero.exp_le_exp] at ha
    rw [← WithZero.exp_log h0.2, ← WithZero.exp_zero, WithZero.exp_le_exp] at hc
    rw [← WithZero.exp_log h0.1, ← WithZero.exp_log h0.2, ← WithZero.exp_add, WithZero.exp_inj] at hp
    by_cases h1 : WithZero.log (la.valuation K (β a)) = 0
    · exact Or.inl (hun a (by rw [← WithZero.exp_log h0.1, h1, WithZero.exp_zero]))
    · exact Or.inr (hun c (by
        rw [← WithZero.exp_log h0.2, show WithZero.log (la.valuation K (β c)) = 0 by omega, WithZero.exp_zero]))
end GlobalTheory.PlaceLocalRing
