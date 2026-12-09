-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.originThresholdCases
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:01.524723+00:00
-- url     : https://prove2.me/submissions/c0bc07ec-8705-4e93-a243-0ae6e38c793a

import Mathlib.Data.EReal.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (θ p q σ d w : ℝ) (m : ℝ≥0∞) (r : EReal)
    (hp : 0 < p) (hσ0 : 0 ≤ σ)
    (hGauss : 0 < σ → w = 0 ∧ r = ((2/σ^2 : ℝ) : EReal))
    (hInfinite : σ = 0 → m = ⊤ → r = ⊤)
    (hFinite : σ = 0 → m < ⊤ →
      0 < d ∧ w = 1/d ∧ r = (((q+m.toReal)/d^2 : ℝ) : EReal)) :
    (((θ*(θ-p*w)/p : ℝ) : EReal) < r) ↔
      (0 < σ ∧ θ^2/p < 2/σ^2) ∨ (σ = 0 ∧ m = ⊤) ∨
      (σ = 0 ∧ m < ⊤ ∧ d*θ/p*(θ-p/d) < (q+m.toReal)/d) := by
  rcases hσ0.eq_or_lt with hzero | hpos
  · have hs : σ = 0 := hzero.symm
    by_cases hm : m = ⊤
    · simp [hs, hm, hInfinite hs hm]
    · have hfin : m < ⊤ := lt_top_iff_ne_top.mpr hm
      obtain ⟨hd, hw, hr⟩ := hFinite hs hfin
      rw [hr, EReal.coe_lt_coe_iff, hw]
      simp only [hs, lt_self_iff_false, false_and, false_or, true_and, hm, hfin]
      have hR : d*((q+m.toReal)/d^2) = (q+m.toReal)/d := by
        field_simp [hd.ne'] <;> ring
      have hh : d*(θ*(θ-p*(1/d))/p) = d*θ/p*(θ-p/d) := by ring
      exact ((mul_lt_mul_iff_right₀ hd).symm).trans (by rw [hh,hR])
  · obtain ⟨hw, hr⟩ := hGauss hpos
    rw [hr, EReal.coe_lt_coe_iff, hw]
    simp only [hpos, true_and, hpos.ne', false_and, or_false, mul_zero, sub_zero, sq]
