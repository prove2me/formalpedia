-- Prove2me | solution 1 for Noba2018.Periodic.pickDenominatorUniform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:45:17.740502+00:00
-- url     : https://prove2.me/submissions/61dfc217-cc13-4ef1-8785-de77014f0a11

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (M ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (z : ℂ) (t : ℝ),
      ‖z‖ ≤ M → (ε ≤ z.im ∨ ε ≤ z.re) → 0 ≤ t →
        1+t ≤ C * ‖z+(t:ℂ)‖ := by
  let C := max (2:ℝ) ((2*M+3)/ε)
  have hc : 0 < C := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨C,hc,?_⟩
  intro z t hM hz ht
  have hn : ε ≤ ‖z+(t:ℂ)‖ := by
    rcases hz with hzi | hzr
    · have hpos : 0 < (z+(t:ℂ)).im := by simpa using hε.trans_le hzi
      have he := Complex.abs_im_le_norm (z+(t:ℂ))
      rw [abs_of_pos hpos] at he
      simpa using hzi.trans (show z.im ≤ ‖z+(t:ℂ)‖ by simpa using he)
    · have hzrt : ε ≤ (z+(t:ℂ)).re := by simp only [Complex.add_re,Complex.ofReal_re]; linarith
      exact hzrt.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  by_cases hh : t ≤ 2*M+2
  · have hm : 0 ≤ (2*M+3)/ε := div_nonneg (by linarith) hε.le
    calc
      1+t ≤ 2*M+3 := by linarith
      _ = ((2*M+3)/ε)*ε := (div_mul_cancel₀ _ hε.ne').symm
      _ ≤ ((2*M+3)/ε)*‖z+(t:ℂ)‖ := mul_le_mul_of_nonneg_left hn hm
      _ ≤ C*‖z+(t:ℂ)‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have htri : t ≤ ‖z+(t:ℂ)‖ + ‖z‖ := by
      calc
        t = ‖(t:ℂ)‖ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
        _ = ‖(z+(t:ℂ))-z‖ := by rw [show (z+(t:ℂ))-z = (t:ℂ) by ring]
        _ ≤ _ := norm_sub_le _ _
    calc
      1+t ≤ 2*‖z+(t:ℂ)‖ := by linarith
      _ ≤ C*‖z+(t:ℂ)‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

