-- Prove2me | solution 1 for OnlineRealSampling.Exact.corollary_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:09.96135+00:00
-- url     : https://prove2.me/submissions/e41e9d11-287b-42a2-bd43-656714d85fe3

import Mathlib
import Definitions.hex_64.hex_39.Def_OnlineRealSampling_Exact_Oracle
import Theorems.hex_05.hex_b4.Thm_OnlineRealSampling_Exact_lemma_C_1

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F15C2

lemma max_pos' (x : ℝ) : 0 < max x (Real.exp 1) := lt_max_of_lt_right (Real.exp_pos 1)

lemma one_le_slog (x : ℝ) : 1 ≤ slog x := by
  unfold slog
  rw [Real.le_log_iff_exp_le (max_pos' x)]
  exact le_max_right _ _

lemma slog_mono {x y : ℝ} (h : x ≤ y) : slog x ≤ slog y := by
  unfold slog
  exact Real.log_le_log (max_pos' x) (max_le_max h le_rfl)

end F15C2

open F15C2 in
theorem solution :
    ∃ C : ℝ, ∀ a : ℕ → ℝ, (∀ i, 0 ≤ a i) → HasSum a 1 →
      ∑' i : ℕ, ENNReal.ofReal (a i * lg (1 / a i)) ≤
        ENNReal.ofReal C * ∑' i : ℕ, ENNReal.ofReal (a i * slog i) := by
  obtain ⟨c, hc, hC1⟩ := lemma_C_1 1 1 le_rfl le_rfl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c / Real.log 2, ?_⟩
  intro a ha hA
  have main := hC1 (fun _ y => slog y)
    (fun x y _ _ => le_trans zero_le_one (one_le_slog y))
    (fun _ _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ _ hyy => slog_mono hyy)
    (by
      intro x y x' y' hx' hxx hy' hyy
      simp only [Real.rpow_one, one_mul]
      have a1 := one_le_slog x; have a2 := one_le_slog y
      have a3 := one_le_slog x'; have a4 := one_le_slog y'
      have hm := slog_mono hxx
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ slog y * slog y')])
    a ha hA
  calc ∑' i : ℕ, ENNReal.ofReal (a i * lg (1 / a i))
      ≤ ∑' i : ℕ, ENNReal.ofReal (1 / Real.log 2) * ENNReal.ofReal (a i * slog (1 / a i)) := by
        refine ENNReal.tsum_le_tsum (fun i => ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rcases (ha i).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        unfold lg
        rw [Real.logb]
        have hlog : Real.log (1 / a i) ≤ slog (1 / a i) := by
          unfold slog; exact Real.log_le_log (by positivity) (le_max_left _ _)
        rw [mul_div_assoc', div_le_iff₀ hl2]
        field_simp
        nlinarith [ha i]
    _ = ENNReal.ofReal (1 / Real.log 2) * ∑' i : ℕ, ENNReal.ofReal (a i * slog (1 / a i)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1 / Real.log 2) * (ENNReal.ofReal c * ∑' i : ℕ, ENNReal.ofReal (a i * slog i)) := by
        gcongr
    _ = ENNReal.ofReal (c / Real.log 2) * ∑' i : ℕ, ENNReal.ofReal (a i * slog i) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
