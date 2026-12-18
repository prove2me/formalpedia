-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_3_interval_ends
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:26:50.77543+00:00
-- url     : https://prove2.me/submissions/0d42c125-3d86-4077-8143-fe1e0b702ac2

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1
import Theorems.hex_8f.hex_ca.Thm_CarbonPricingTraffic_beckmann_convex_potential
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique
import Theorems.hex_bb.hex_25.Thm_CarbonPricingTraffic_theorem_5_3_below_budget

namespace CarbonPricingTraffic.E53

open PANetwork

theorem G_mono (N : PANetwork) (hN : N.WellFormed) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t)
    (x y : N.PFlow) (hx : x ∈ N.WEq hN s) (hy : y ∈ N.WEq hN t) : N.Gx y ≤ N.Gx x :=
  (lemma_4_1 (N.toInst hN) N.tau _ (beckmann_convex_potential N hN) N.pathExt
    (fun ip => List.sum_nonneg (by
      intro a ha
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
      exact hN.2.2.2.2.2.1 e)) s t hs hst x y hx hy).1

theorem main (N : PANetwork) (hN : N.WellFormed) (B : ℝ) (hB : 0 ≤ B) :
    (∀ q : ℝ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q → 0 < q →
      ∀ x ∈ N.WEq hN q, N.Gx x = B) ∧
    (∀ u : ℝ, IsGreatest {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} u → 0 < u →
      IsGreatest {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x = B} u ∧
        ∀ t, u < t → ∀ x ∈ N.WEq hN t, N.Gx x < B) := by
  refine ⟨fun q hq hqpos x hx => ?_, fun u hu hupos => ?_⟩
  · obtain ⟨hq0, y, hy, hGy⟩ := hq.1
    have hxy := (equilibrium_edge_loads_unique N hN q hq0 x y hx hy).2
    by_contra hne
    have hlt : N.Gx x < B := lt_of_le_of_ne (hxy ▸ hGy) hne
    have := (theorem_5_3_below_budget N hN B q hB hq x hx hlt).1
    linarith
  · obtain ⟨⟨y, hu0, hy, hGy, hc⟩, hub⟩ := hu
    have hGyB : N.Gx y = B := by
      have : (N.toInst hN).G1 N.pathExt y - B = 0 := (mul_eq_zero.1 hc).resolve_left hupos.ne'
      exact sub_eq_zero.1 this
    have hme : ∀ t, 0 ≤ t → ∀ x ∈ N.WEq hN t, N.Gx x = B →
        (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B t := fun t ht x hx hG =>
      ⟨x, ht, hx, hG.le, by
        show t * (N.Gx x - B) = 0
        rw [hG, sub_self, mul_zero]⟩
    refine ⟨⟨⟨hu0, y, hy, hGyB⟩, fun t ⟨ht, x, hx, hG⟩ => hub (hme t ht x hx hG)⟩,
      fun t hut x hx => ?_⟩
    have h1 := G_mono N hN u t hu0 hut y x hy hx
    rcases lt_or_eq_of_le (hGyB ▸ h1) with h | h
    · exact h
    · have := hub (hme t (le_trans hu0 hut.le) x hx h)
      linarith

end CarbonPricingTraffic.E53

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (B : ℝ) (hB : 0 ≤ B) :
    (∀ q : ℝ, IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q → 0 < q →
      ∀ x ∈ N.WEq hN q, N.Gx x = B) ∧
    (∀ u : ℝ, IsGreatest {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} u → 0 < u →
      IsGreatest {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x = B} u ∧
        ∀ t, u < t → ∀ x ∈ N.WEq hN t, N.Gx x < B) :=
  CarbonPricingTraffic.E53.main N hN B hB
