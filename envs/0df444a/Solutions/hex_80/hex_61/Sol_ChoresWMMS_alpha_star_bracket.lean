-- Prove2me | solution 1 for ChoresWMMS.alpha_star_bracket
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:00:19.535887+00:00
-- url     : https://prove2.me/submissions/80948f6f-41b8-4db8-8300-bc1864f0836a

import Theorems.hex_8f.hex_b7.Thm_ChoresWMMS_alpha_lower_piece_0
import Theorems.hex_71.hex_75.Thm_ChoresWMMS_alpha_lower_piece_1
import Theorems.hex_a4.hex_8c.Thm_ChoresWMMS_alpha_lower_piece_2

open ChoresWMMS

namespace L41

theorem den_pos {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
  have hρ0 : 0 < ρ := by linarith
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρr
  have h2 : 1 / ρ < (1 + Real.log ρ) / ρ := div_lt_div_of_pos_right (by linarith) hρ0
  linarith

theorem logρ0 : (194979241/2000000000 : ℝ) ≤ Real.log (689/625 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (64/689 : ℝ)) (by norm_num [abs_of_pos]) 8
  have h1 : Real.log (1 - (64/689 : ℝ)) = - Real.log (689/625 : ℝ) := by
    rw [show (1 : ℝ) - (64/689 : ℝ) = ((689/625 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  linarith [h2.1, h2.2]

theorem logg0 : Real.log (15109/5512 : ℝ) ≤ (2520907649/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (4085/15109 : ℝ)) (by norm_num [abs_of_pos]) 16
  have h1 : Real.log (1 - (4085/15109 : ℝ)) = - Real.log (15109/11024 : ℝ) := by
    rw [show (1 : ℝ) - (4085/15109 : ℝ) = ((15109/11024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have u2 := Real.log_two_lt_d9
  have e : Real.log (15109/5512 : ℝ) = Real.log 2 + Real.log (15109/11024 : ℝ) := by
    rw [show (15109/5512 : ℝ) = (2:ℝ) * (15109/11024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]; linarith [h2.1, h2.2]

end L41

open L41

theorem solution :
    (∀ ρ r : ℝ, 1 < ρ → ρ < r →
      (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) ∧
    ((1 : ℝ) < 1.1024 ∧ (1.1024 : ℝ) < 3.0218 ∧
      (1.1024 : ℝ) + (1 + Real.log (3.0218 / 1.1024)) / ((1 + Real.log 1.1024) / 1.1024 - 1 / 3.0218)
        ≤ 4.12424) := by
  refine ⟨fun ρ r hρ hρr => ?_, by norm_num, by norm_num, ?_⟩
  · have e : (4.1242 : ℝ) = 20621 / 5000 := by norm_num
    rw [e]
    rcases le_or_gt ρ (20621 / 5000) with hc | hc
    · rw [← e]
      rcases le_or_gt ρ (576602729/524288000) with h1 | h1
      · exact alpha_lower_piece_0 ρ r hρ hρr (le_of_lt hρ) h1
      rcases le_or_gt ρ (724420441/655360000) with h2 | h2
      · exact alpha_lower_piece_1 ρ r hρ hρr (le_of_lt h1) h2
      · exact alpha_lower_piece_2 ρ r hρ hρr (le_of_lt h2) hc
    · have hA := den_pos hρ hρr
      have hl : 0 < Real.log (r / ρ) := Real.log_pos ((one_lt_div (by linarith)).2 hρr)
      have : 0 < (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := div_pos (by linarith) hA
      linarith
  · have hL := logρ0
    have hU := logg0
    rw [show (3.0218 : ℝ) / 1.1024 = (15109/5512 : ℝ) by norm_num]
    rw [show (1.1024 : ℝ) = (689/625 : ℝ) by norm_num]
    rw [show (3.0218 : ℝ) = (15109/5000 : ℝ) by norm_num]
    have hden : (0 : ℝ) < (1 + Real.log (689/625 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) := by
      have : (1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) ≤ (1 + Real.log (689/625 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) := by
        have := div_le_div_of_nonneg_right (show 1 + (194979241/2000000000 : ℝ) ≤ 1 + Real.log (689/625 : ℝ) by linarith) (show (0:ℝ) ≤ (689/625 : ℝ) by norm_num)
        linarith
      have h0 : (0 : ℝ) < (1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ) := by norm_num
      linarith
    have hnum : 0 ≤ 1 + Real.log (15109/5512 : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (15109/5512 : ℝ) by norm_num); linarith
    have step : (1 + Real.log (15109/5512 : ℝ)) / ((1 + Real.log (689/625 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ)) ≤
        (1 + (2520907649/2500000000 : ℝ)) / ((1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ)) := by
      apply div_le_div₀ (by norm_num) (by linarith) (by norm_num)
      have := div_le_div_of_nonneg_right (show 1 + (194979241/2000000000 : ℝ) ≤ 1 + Real.log (689/625 : ℝ) by linarith) (show (0:ℝ) ≤ (689/625 : ℝ) by norm_num)
      linarith
    have fin : (689/625 : ℝ) + (1 + (2520907649/2500000000 : ℝ)) / ((1 + (194979241/2000000000 : ℝ)) / (689/625 : ℝ) - 1 / (15109/5000 : ℝ)) ≤ (4.12424 : ℝ) := by norm_num
    linarith
