-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_pricing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:52:01.337518+00:00
-- url     : https://prove2.me/submissions/7200e8df-017d-4c8e-b7c3-88352ebc4082

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_2f.hex_87.Thm_CarbonPricingTraffic_theorem_4_2_monotone_constant
import Theorems.hex_95.hex_c6.Thm_CarbonPricingTraffic_lemma_4_1_monotone_consequences

open CarbonPricingTraffic in
theorem solution (N : Inst) {S : Type} [Fintype S] (τ : S → N.Flow → N.Flow)
    (hτ : ∀ s, ContinuousOn (τ s) N.feasible)
    (hmon : ∀ s, ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      0 ≤ ∑ ip, (τ s x ip - τ s y ip) * (x ip - y ip))
    (g : S → N.Path → ℝ) (hg : ∀ s ip, 0 ≤ g s ip) (B : ℝ)
    (hB : ∀ s, ∃ y ∈ N.feasible, N.G1 (g s) y < B) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ s : S,
      (N.WE1 (τ s) (g s) t).Nonempty ∧ ∀ x ∈ N.WE1 (τ s) (g s) t, N.G1 (g s) x ≤ B := by
  have hper : ∀ s, ∃ l : ℝ, 0 ≤ l ∧ ∃ x₀ ∈ N.WE1 (τ s) (g s) l, N.G1 (g s) x₀ ≤ B := by
    intro s
    obtain ⟨y, hy, hyB⟩ := hB s
    have hGy : 0 ≤ N.G1 (g s) y := Finset.sum_nonneg fun ip _ => mul_nonneg (hg s ip) (hy.1 ip)
    have hBpos : 0 < B := lt_of_le_of_lt hGy hyB
    have hU : ∑ j : Unit, Inst.totalExt (Inst.constExt (fun (_ : Unit) => g s)) j y /
        (fun _ => B) j < 1 := by
      rw [Fintype.sum_unique]
      exact (div_lt_one hBpos).2 hyB
    have h := theorem_4_2_monotone_constant N (τ s) (hmon s) (hτ s) (fun (_ : Unit) => g s)
      (fun _ ip => hg s ip) (fun _ => B) (fun _ => hBpos.le) y hy (fun _ => hyB) hU
    obtain ⟨h0, ⟨x₀, hx₀⟩, hall, -⟩ := h
    exact ⟨_, h0 (), x₀, hx₀, hall x₀ hx₀ ()⟩
  choose l hl0 x₀ hx₀ hx₀B using hper
  refine ⟨∑ s, l s + 1, by
    have : 0 ≤ ∑ s, l s := Finset.sum_nonneg fun s _ => hl0 s
    linarith, fun t ht s => ?_⟩
  have hls : l s < t := by
    have : l s ≤ ∑ s, l s :=
      Finset.single_le_sum (f := l) (fun s _ => hl0 s) (Finset.mem_univ s)
    linarith
  have hB0 : 0 ≤ B := by
    have : 0 ≤ N.G1 (g s) (x₀ s) :=
      Finset.sum_nonneg fun ip _ => mul_nonneg (hg s ip) ((hx₀ s).1.1 ip)
    linarith [hx₀B s]
  obtain ⟨hne, hallt, -⟩ :=
    (lemma_4_1_monotone_consequences N (τ s) (hτ s) (hmon s) (g s)).1 B hB0 (l s) (hl0 s)
      (x₀ s) (hx₀ s) (hx₀B s) t hls
  exact ⟨hne, hallt⟩
