-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_polynomial_carbon_poa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:26.96414+00:00
-- url     : https://prove2.me/submissions/a6720b44-7c99-45a5-9e7c-ddcf54ab2545

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_03.hex_1d.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_smooth
import Theorems.hex_30.hex_a0.Thm_CarbonPricingTraffic_section_3_2_carbon_inclusive_poa

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (σ : ℝ) (hσ : 0 ≤ σ) :
    let τ : N.Flow → N.Flow := fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)
    ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤
        1 / (1 - betaFn d) * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by
  intro τ x hx y hy
  have hs : IsSmooth N τ 1 (betaFn d) := corollary_4_3_polynomial_smooth N δ hδ K d hd hK a ha
  exact (section_3_2_carbon_inclusive_poa N τ 1 (betaFn d) hs le_rfl g0 hg0 σ hσ).2 x hx y hy
