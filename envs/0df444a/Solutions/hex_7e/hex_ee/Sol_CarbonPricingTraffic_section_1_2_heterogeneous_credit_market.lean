-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_credit_market
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:07:38.479742+00:00
-- url     : https://prove2.me/submissions/16458875-e870-4722-8f90-d9b7557b9604

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (v : N.I → ℝ) (hv : ∀ i, 0 < v i)
    (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ ∃ x : N.Flow,
      N.IsWardrop (fun x ip => τ x ip + ∑ j, price j / v ip.1 * g0 j ip) x ∧
      N.Respects (Inst.constExt g0) B x ∧
      ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0 := by
  have hτ' : ContinuousOn (fun x ip => v ip.1 * τ x ip) N.feasible :=
    continuousOn_pi.2 fun ip =>
      continuousOn_const.mul ((continuous_apply ip).comp_continuousOn hτ)
  obtain ⟨price, hp, x, hx, hR, hcs⟩ :=
    section_5_3_market_equilibrium_feasible N (fun x ip => v ip.1 * τ x ip) hτ' g0 B hB
  refine ⟨price, hp, x, ⟨hx.1, fun i p q hpos => ?_⟩, hR, hcs⟩
  have h := hx.2 i p q hpos
  simp only [Inst.pricedCost, Inst.constExt] at h
  have hvi := hv i
  have key : ∀ r : N.P i, τ x ⟨i, r⟩ + ∑ j, price j / v i * g0 j ⟨i, r⟩ =
      (v i * τ x ⟨i, r⟩ + ∑ j, price j * g0 j ⟨i, r⟩) / v i := by
    intro r
    rw [add_div, Finset.sum_div, mul_div_cancel_left₀ _ hvi.ne']
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  show τ x ⟨i, p⟩ + ∑ j, price j / v i * g0 j ⟨i, p⟩ ≤ τ x ⟨i, q⟩ + ∑ j, price j / v i * g0 j ⟨i, q⟩
  rw [key p, key q]
  exact div_le_div_of_nonneg_right h hvi.le
