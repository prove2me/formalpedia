-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_3_unbounded_iff_min_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:20:03.944903+00:00
-- url     : https://prove2.me/submissions/f3bba7bf-2fd2-4c72-8e44-b4698968e9e1

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1
import Theorems.hex_8f.hex_ca.Thm_CarbonPricingTraffic_beckmann_convex_potential
import Theorems.hex_11.hex_4a.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable
import Theorems.hex_84.hex_f1.Thm_CarbonPricingTraffic_claim_5_1
import Theorems.hex_8a.hex_fc.Thm_CarbonPricingTraffic_price_threshold_bound

namespace CarbonPricingTraffic.M53

open PANetwork

theorem pathExt_nonneg (N : PANetwork) (hN : N.WellFormed) (ip : Σ i : Fin N.nI, N.SPath i) :
    0 ≤ N.pathExt ip :=
  List.sum_nonneg (by
    intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
    exact hN.2.2.2.2.2.1 e)

theorem G_mono (N : PANetwork) (hN : N.WellFormed) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t)
    (x y : N.PFlow) (hx : x ∈ N.WEq hN s) (hy : y ∈ N.WEq hN t) : N.Gx y ≤ N.Gx x :=
  (lemma_4_1 (N.toInst hN) N.tau _ (beckmann_convex_potential N hN) N.pathExt
    (pathExt_nonneg N hN) s t hs hst x y hx hy).1

theorem below (N : PANetwork) (hN : N.WellFormed) (B q : ℝ) (hB : 0 ≤ B)
    (hq : IsLeast {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ≤ B} q) (x : N.PFlow)
    (hx : x ∈ N.WEq hN q) (hGx : N.Gx x < B) :
    q = 0 ∧ {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} = {0} := by
  have hq0 : 0 ≤ q := hq.1.1
  have hqz : q = 0 := by
    by_contra hne
    have hpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hne)
    set L := {t : ℝ | 0 ≤ t ∧ ∃ z ∈ (N.toInst hN).WE1 N.tau N.pathExt t,
      (N.toInst hN).G1 N.pathExt z ∈ Set.Ici B}
    have hL : IsClosed L := claim_5_1 (N.toInst hN) N.tau _ (beckmann_convex_potential N hN)
      N.pathExt (pathExt_nonneg N hN) (Set.Ici B) isClosed_Ici (fun z hz => le_trans hB hz)
    have hsub : Set.Ico 0 q ⊆ L := by
      intro t ht
      obtain ⟨z, _, _, hz⟩ := lemma_5_2_qp_solvable N hN t ht.1
      refine ⟨ht.1, z.1, hz, ?_⟩
      show B ≤ N.Gx z.1
      by_contra hlt
      push Not at hlt
      have := hq.2 ⟨ht.1, z.1, hz, hlt.le⟩
      linarith [ht.2]
    have hcl : Set.Icc 0 q ⊆ L := by
      rw [← closure_Ico (ne_of_lt hpos)]
      exact hL.closure_subset_iff.2 hsub
    obtain ⟨_, z, hz, hzB⟩ := hcl ⟨hq0, le_rfl⟩
    have hzB' : B ≤ N.Gx z := hzB
    have := (equilibrium_edge_loads_unique N hN q hq0 x z hx hz).2
    linarith
  refine ⟨hqz, ?_⟩
  subst hqz
  ext s
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hs0, hy, hGy, hc⟩
    by_contra hs
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hGyB : N.Gx y = B := by
      have : N.Gx y - B = 0 := (mul_eq_zero.1 hc).resolve_left hspos.ne'
      linarith
    have := G_mono N hN 0 s le_rfl hspos x y hx hy
    change N.Gx y ≤ N.Gx x at this
    linarith
  · rintro rfl
    exact ⟨x, le_rfl, hx, hGx.le, zero_mul _⟩

theorem unbounded (N : PANetwork) (hN : N.WellFormed)
    (hint : ∀ e, ∃ n : ℤ, N.ext e = n) (B : ℝ)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    ¬ BddAbove {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} ↔
      ∀ y ∈ (N.toInst hN).feasible, B ≤ N.Gx y := by
  set th := ∑ e, N.travelCost e (∑ i, N.dem i)
  obtain ⟨x0, hx0, hB0⟩ := hfeas
  constructor
  · intro hub y hy
    rw [not_bddAbove_iff] at hub
    obtain ⟨s, ⟨z, hs0, hz, hGz, hc⟩, hs⟩ := hub (max th 0)
    have hspos : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hGzB : N.Gx z = B := by
      have : N.Gx z - B = 0 := (mul_eq_zero.1 hc).resolve_left hspos.ne'
      change (N.toInst hN).G1 N.pathExt z - B = 0 at this
      exact sub_eq_zero.1 this
    have := price_threshold_bound N hN hint s (lt_of_le_of_lt (le_max_left _ _) hs) z hz y hy
    linarith
  · intro hmin
    rw [not_bddAbove_iff]
    intro r
    set s := max r th + 1
    have hs0 : 0 ≤ s := by
      have : 0 ≤ th := Finset.sum_nonneg fun e _ =>
        hN.2.2.2.2.2.2.2.2 e _ (Finset.sum_nonneg fun i _ => (hN.1 i).le)
      have := le_max_right r th
      linarith
    obtain ⟨z, _, _, hz⟩ := lemma_5_2_qp_solvable N hN s hs0
    have h1 := price_threshold_bound N hN hint s (by
      have := le_max_right r th; linarith) z.1 hz x0 hx0
    have h2 := hmin z.1 hz.1
    refine ⟨s, ⟨z.1, hs0, hz, ?_, ?_⟩, by have := le_max_left r th; linarith⟩
    · show N.Gx z.1 ≤ B; linarith
    · show s * (N.Gx z.1 - B) = 0
      have : N.Gx z.1 = B := le_antisymm (by linarith) h2
      rw [this, sub_self, mul_zero]

end CarbonPricingTraffic.M53

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed)
    (hint : ∀ e, ∃ n : ℤ, N.ext e = n) (B : ℝ)
    (hfeas : ∃ x ∈ (N.toInst hN).feasible, N.Gx x ≤ B) :
    ¬ BddAbove {s : ℝ | (N.toInst hN).IsMarketEqPrice N.tau N.pathExt B s} ↔
      ∀ y ∈ (N.toInst hN).feasible, B ≤ N.Gx y :=
  CarbonPricingTraffic.M53.unbounded N hN hint B hfeas
