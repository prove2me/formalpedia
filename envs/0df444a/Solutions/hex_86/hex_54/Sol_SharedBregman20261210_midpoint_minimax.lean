-- Prove2me | solution 1 for SharedBregman20261210.midpoint_minimax
-- status  : ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T20:34:23.083375+00:00
-- url     : https://prove2.me/submissions/117a7e86-1459-4460-b70f-ecc716e3be9f

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_a0.hex_2d.Def_SharedBregman20261210_Curvature

open SharedBregman20261210

theorem solution
    (S : Set ℝ) (lower upper B : ℝ → ℝ) (R : ℝ)
    (hLower : ∀ s ∈ S, 0 ≤ lower s)
    (hord : ∀ s ∈ S, lower s ≤ upper s)
    (hB : ∀ s ∈ S, 0 < B s)
    (hmid : ∀ s ∈ S, 0 < midpoint lower upper s)
    (hR : IsLUB (spread lower upper B '' S) R) :
    commonRateAtMost S lower upper B (midpoint lower upper) R ∧
      ∀ (v : ℝ → ℝ) (r : ℝ), (∀ s ∈ S, 0 < v s) →
        commonRateAtMost S lower upper B v r → R ≤ r := by
  have hspreadPos : ∀ s ∈ S, 0 < upper s + lower s + 2 * B s := by
    intro s hs
    linarith [hLower s hs, hord s hs, hB s hs]
  constructor
  · intro s hs
    have hM := hmid s hs
    have hden := add_pos hM (hB s hs)
    have hR' := hR.1 ⟨s, hs, rfl⟩
    have hineq := (div_le_iff₀ (hspreadPos s hs)).1 hR'
    have hlo : 0 ≤ midpoint lower upper s - lower s := by
      unfold midpoint
      linarith [hord s hs]
    have hhi : midpoint lower upper s - upper s ≤ 0 := by
      unfold midpoint
      linarith [hord s hs]
    constructor
    · rw [abs_of_nonneg hlo]
      apply (div_le_iff₀ hden).2
      unfold midpoint
      nlinarith only [hineq]
    · rw [abs_of_nonpos hhi]
      apply (div_le_iff₀ hden).2
      unfold midpoint
      nlinarith only [hineq]
  · intro v r hv hfit
    apply hR.2
    rintro _ ⟨s, hs, rfl⟩
    have hden := add_pos (hv s hs) (hB s hs)
    have hM := hmid s hs
    have hLoB : 0 ≤ lower s + B s := by linarith [hLower s hs, hB s hs]
    have hHiB : 0 ≤ upper s + B s := by linarith [hLoB, hord s hs]
    obtain ⟨hLo, hHi⟩ := hfit s hs
    by_cases h : v s ≤ midpoint lower upper s
    · have hneg : v s - upper s ≤ 0 := by
        unfold midpoint at h
        linarith [hord s hs]
      rw [abs_of_nonpos hneg] at hHi
      refine le_trans ?_ hHi
      apply (div_le_div_iff₀ (hspreadPos s hs) hden).2
      have prod := mul_nonneg (sub_nonneg.mpr h) hHiB
      unfold midpoint at prod
      nlinarith only [prod]
    · have hge : midpoint lower upper s ≤ v s := (lt_of_not_ge h).le
      have hpos : 0 ≤ v s - lower s := by
        unfold midpoint at hge
        linarith [hord s hs]
      rw [abs_of_nonneg hpos] at hLo
      refine le_trans ?_ hLo
      apply (div_le_div_iff₀ (hspreadPos s hs) hden).2
      have prod := mul_nonneg (sub_nonneg.mpr hge) hLoB
      unfold midpoint at prod
      nlinarith only [prod]
