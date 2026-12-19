-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.integral_sign_change_monotone
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:40:21.477667+00:00
-- url     : https://prove2.me/submissions/6c0dbd48-ef7d-4746-bab9-1a92b4438059

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open Set

theorem solution {W h : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1)
    (hleft : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ W t)
    (hright : ∀ t ∈ Ioo c (1 : ℝ), W t ≤ 0)
    (hmono : MonotoneOn h (Ioc (0 : ℝ) 1))
    (hW : IntervalIntegrable W MeasureTheory.volume 0 1)
    (hWh : IntervalIntegrable (fun t => W t * h t) MeasureTheory.volume 0 1) :
    (∫ t in (0 : ℝ)..1, W t * h t) ≤ h c * (∫ t in (0 : ℝ)..1, W t) := by
  calc
    (∫ t in (0 : ℝ)..1, W t * h t) ≤ ∫ t in (0 : ℝ)..1, W t * h c := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
        hWh (hW.mul_const (h c))
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      rcases lt_trichotomy t c with hlt | heq | hgt
      · exact mul_le_mul_of_nonneg_left (hmono ht' hc hlt.le) (hleft t ⟨ht.1, hlt⟩)
      · subst t
        exact le_refl _
      · exact mul_le_mul_of_nonpos_left (hmono hc ht' hgt.le) (hright t ⟨hgt, ht.2⟩)
    _ = h c * (∫ t in (0 : ℝ)..1, W t) := by
      rw [intervalIntegral.integral_mul_const]
      ring
