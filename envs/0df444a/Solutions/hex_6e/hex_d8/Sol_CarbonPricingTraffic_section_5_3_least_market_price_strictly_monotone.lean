-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_least_market_price_strictly_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:10:37.094438+00:00
-- url     : https://prove2.me/submissions/7fa73ccb-a2f2-4e9c-9a51-db1ff9a128c3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_2b.hex_c5.Thm_CarbonPricingTraffic_section_4_3_minimal_price_strictly_monotone
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g1 : N.Path → ℝ) (B t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hB : ∃ x ∈ N.WE1 τ g1 t₀, N.G1 g1 x ≤ B) :
    ∃ ts : ℝ, 0 ≤ ts ∧ ts ≤ t₀ ∧ (∃! x, N.IsMarketEquilibrium τ g1 B x ts) ∧
      ∀ t, N.IsMarketEqPrice τ g1 B t → ts ≤ t := by
  obtain ⟨ts, h0, hle, habove, hbelow, hbind⟩ :=
    section_4_3_minimal_price_strictly_monotone N τ hτ hsm g1 B t₀ ht₀ hB
  obtain ⟨xf, hWE, -⟩ :=
    (section_4_3_strictly_monotone_equilibrium_map N τ hτ hsm (fun (_ : Unit) => g1)).1
  have hW : ∀ t : ℝ, N.WE1 τ g1 t = {xf (fun _ => t)} := fun t => hWE (fun _ => t)
  have hmem : xf (fun _ => ts) ∈ N.WE1 τ g1 ts := by rw [hW]; rfl
  refine ⟨ts, h0, hle, ⟨xf (fun _ => ts), ⟨h0, hmem, habove ts le_rfl _ hmem, ?_⟩, ?_⟩, ?_⟩
  · rcases h0.lt_or_eq with hpos | hz
    · rw [hbind hpos _ hmem]; ring
    · rw [← hz]; ring
  · intro y hy
    have := hy.2.1
    rw [hW] at this
    exact this
  · rintro t ⟨x, ht0, hx, hxB, -⟩
    by_contra hlt
    push Not at hlt
    exact absurd hxB (not_le.2 (hbelow t ht0 hlt x hx))
