-- Prove2me | solution 1 for WelshChromaticSharp.product_welsh_preservation
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:09:11.64656+00:00
-- url     : https://prove2.me/submissions/71f0e97c-dabd-46b3-b5b2-9d9f19751d4e

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution (fm f0 fp gm g0 gp : Int) :
    ((f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp) =
      (f0 * f0) * (g0 * g0 - gm * gp) + (gm * gp) * (f0 * f0 - fm * fp)) ∧
    (0 ≤ gm * gp → 0 ≤ f0 * f0 - fm * fp → 0 ≤ g0 * g0 - gm * gp →
      0 ≤ (f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp)) := by
  have hid : (f0 * g0) * (f0 * g0) - (fm * gm) * (fp * gp) =
      (f0 * f0) * (g0 * g0 - gm * gp) + (gm * gp) * (f0 * f0 - fm * fp) := by grind
  refine ⟨hid, ?_⟩
  intro hg hf hg'
  rw [hid]
  have sq : 0 ≤ f0 * f0 := by
    by_cases h : 0 ≤ f0
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  exact Int.add_nonneg (Int.mul_nonneg sq hg')
    (Int.mul_nonneg hg hf)
