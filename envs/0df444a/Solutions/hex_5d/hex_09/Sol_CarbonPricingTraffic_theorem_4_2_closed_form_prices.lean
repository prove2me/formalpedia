-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_4_2_closed_form_prices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:20:17.088232+00:00
-- url     : https://prove2.me/submissions/fa2c90ea-997c-4d49-a973-32cf1772d416

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_c1.hex_64.Thm_CarbonPricingTraffic_theorem_4_2_without_potential
import Theorems.hex_b2.hex_04.Thm_CarbonPricingTraffic_theorem_4_2_gap_formula

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (∑ ip, τ y ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
        (fun p : N.P i => τ y ⟨i, p⟩) + 1) / ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (∑ ip, τ y ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
        (fun p : N.P i => τ y ⟨i, p⟩) + 1) /
          ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    ∀ x ∈ N.WE τ g (fun j => (∑ ip, τ y ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
        (fun p : N.P i => τ y ⟨i, p⟩) + 1) / ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x := by
  have h := theorem_4_2_without_potential N τ Φ hΦ hτ g hg α β hsmooth B hB y hy hyB ρ hρ
  rw [(theorem_4_2_gap_formula N (τ y) y).2] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩
