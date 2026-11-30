-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptInputs.order_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:45.636501+00:00
-- url     : https://prove2.me/submissions/37ca6a3d-d3a6-4def-904b-652646188046

import Mathlib
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
import Definitions.hex_eb.hex_40.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_DivMemLineLat
import Theorems.hex_eb.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ratio_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {F' : Type} [Field F']
    [NumberField F'] (ψ : F' →+* Ω) (L : Lat ξ Ω) (s : Ω) (v : HeightOneSpectrum (𝓞 F')) (π : F')
    (hπ : v.valuation F' π = WithZero.exp (-1 : ℤ)) (p : Cpt ξ)
    (hp : ∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) (hf : ¬ unitAt ξ p (ψ π)) {ρ ρ' : ℚ}
    (h : ∃ (m : ℕ) (k : ℤ), 0 < m ∧ (k : ℚ) = m * ρ ∧ ∀ p : Cpt ξ,
      (∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) → OrderAt L s (ψ π) m k p)
    (h' : ∃ (m : ℕ) (k : ℤ), 0 < m ∧ (k : ℚ) = m * ρ' ∧ ∀ p : Cpt ξ,
      (∀ a : F', v.valuation F' a ≤ 1 → ψ a ∈ regAt ξ p) → OrderAt L s (ψ π) m k p) : ρ = ρ' := by
  obtain ⟨m, k, hm, hk, hO⟩ := h
  obtain ⟨m', k', hm', hk', hO'⟩ := h'
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ
    exact absurd hπ.symm WithZero.exp_ne_zero
  have h0 : ψ π ≠ 0 := (map_ne_zero ψ).2 hπ0
  have hle : v.valuation F' π ≤ 1 := by
    rw [hπ]
    exact oneLePart_eq_one.mp rfl
  have hreg : ψ π ∈ regAt ξ p := hp π hle
  have hr := OrderAt.ratio_unique h0 hreg hf (hO p hp) (hO' p hp)
  have hq : (k : ℚ) * (m' : ℚ) = (k' : ℚ) * (m : ℚ) := by exact_mod_cast hr
  rw [hk, hk'] at hq
  have hm0 : (m : ℚ) * (m' : ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast hm'.ne')
  apply mul_left_cancel₀ hm0
  calc (m : ℚ) * m' * ρ = (m * ρ) * m' := by ring
    _ = (m' * ρ') * m := hq
    _ = m * m' * ρ' := by ring
end GlobalTheory.CompanionTheory.Ar.Flat.CptInputs
