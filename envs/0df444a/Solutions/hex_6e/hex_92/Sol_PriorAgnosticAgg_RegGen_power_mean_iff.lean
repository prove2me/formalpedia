-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_power_mean_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:54:33.402657+00:00
-- url     : https://prove2.me/submissions/27882638-d3d4-43b2-b63d-934ab7f0a24c

import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_e0.hex_3b.Thm_PriorAgnosticAgg_RegGen_power_mean_pos_iff
import Theorems.hex_48.hex_85.Thm_PriorAgnosticAgg_RegGen_power_mean_neg_iff

universe u

open PriorAgnosticAgg in
theorem solution (p : ℝ) :
    RegGen.{u} (fun x₁ x₂ =>
        if p = 0 then Real.sqrt (x₁ * x₂)
        else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
        else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p ∧ p ≤ 4 := by
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have hne : p ≠ 0 := hp.ne
    have hnp : ¬ 0 < p := not_lt.mpr hp.le
    simp only [hne, hnp, if_false]
    rw [RegGen_power_mean_neg_iff.{u} p hp]
    constructor
    · intro h; exact ⟨h, by linarith⟩
    · intro h; exact h.1
  · subst hp
    simp only [if_true]
    rw [RegGen_multiplier_certificate.{u}.2]
    norm_num
  · have hne : p ≠ 0 := hp.ne'
    simp only [hne, hp, if_false, if_true]
    rw [RegGen_power_mean_pos_iff.{u} p hp]
    constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
