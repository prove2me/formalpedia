-- Prove2me | solution 1 for LeungSmithContinuity.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:25:17.331154+00:00
-- url     : https://prove2.me/submissions/15ca8180-379e-4bbb-b201-684f88fb3a29

import Mathlib
open Filter Topology

theorem solution (P : ℕ → Type) (g h : ∀ n, P n → ℝ) (F G c : ℝ)
    (hne : ∀ n, 1 ≤ n → Nonempty (P n))
    (hg : ∀ n, 1 ≤ n → BddAbove (Set.range (g n)))
    (hF : Tendsto (fun n : ℕ => (⨆ p, g n p) / (n : ℝ)) atTop (𝓝 F))
    (hG : Tendsto (fun n : ℕ => (⨆ p, h n p) / (n : ℝ)) atTop (𝓝 G))
    (hc : ∀ n, 1 ≤ n → ∀ p, |g n p - h n p| ≤ (n : ℝ) * c) :
    |F - G| ≤ c := by
  have hbd : ∀ n, 1 ≤ n → |(⨆ p, g n p) - (⨆ p, h n p)| ≤ (n : ℝ) * c := by
    intro n hn
    haveI := hne n hn
    have hh : BddAbove (Set.range (h n)) := by
      obtain ⟨M, hM⟩ := hg n hn
      refine ⟨M + n * c, ?_⟩
      rintro _ ⟨p, rfl⟩
      have h1 := abs_le.mp (hc n hn p)
      have h2 : g n p ≤ M := hM ⟨p, rfl⟩
      linarith [h1.1, h1.2]
    have a1 : (⨆ p, g n p) ≤ (⨆ p, h n p) + n * c := by
      apply ciSup_le
      intro p
      have h1 := abs_le.mp (hc n hn p)
      have h2 : h n p ≤ ⨆ p, h n p := le_ciSup hh p
      linarith [h1.1, h1.2]
    have a2 : (⨆ p, h n p) ≤ (⨆ p, g n p) + n * c := by
      apply ciSup_le
      intro p
      have h1 := abs_le.mp (hc n hn p)
      have h2 : g n p ≤ ⨆ p, g n p := le_ciSup (hg n hn) p
      linarith [h1.1, h1.2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ => |(⨆ p, g n p) / (n : ℝ) - (⨆ p, h n p) / (n : ℝ)|) atTop (𝓝 |F - G|) :=
    (hF.sub hG).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith [hbd n hn, mul_comm (n : ℝ) c]
