-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.optimal_sample_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:23.356167+00:00
-- url     : https://prove2.me/submissions/c5020693-9e47-49e0-9bf5-eeccba90a8f8

import Theorems.hex_67.hex_13.Thm_WangRenyiEntropy_Noninteger_noninteger_lower_bound
import Theorems.hex_16.hex_f9.Thm_WangRenyiEntropy_Noninteger_parametric_lower_bound
import Theorems.hex_68.hex_b5.Thm_WangRenyiEntropy_Noninteger_multinomial_upper_bound

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger

theorem solution (α : ℝ) (hα : NonintegerOrder α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∃ n : ℕ, n ≤ Nat.ceil (C * (rateA α d ε + rateB α d ε)) ∧
        MultinomialAchievable α ε d n) ∧
      (∀ n : ℕ, (n : ℝ) < c * (rateA α d ε + rateB α d ε) →
        ∀ A : Estimator (Word d n), ∃ p : Law d,
          successProbability (multinomialLaw n p) A (entropy α p) ε < (2 / 3 : ℝ≥0∞)) := by
  have hα1 : α ≠ 1 := by
    have := hα.2 1
    simpa using this
  obtain ⟨c1, hc1, d1, hd1, ε1, hε1, hε1', H1⟩ := noninteger_lower_bound α hα
  obtain ⟨c2, hc2, d2, hd2, ε2, hε2, hε2', H2⟩ := parametric_lower_bound α hα.1 hα1
  obtain ⟨C, hC, d3, hd3, H3⟩ := multinomial_upper_bound α hα
  refine ⟨min c1 c2 / 2, C, by positivity, hC, max d1 (max d2 d3),
    le_trans hd1 (le_max_left _ _), min ε1 ε2, lt_min hε1 hε2,
    le_trans (min_le_left _ _) hε1', ?_⟩
  intro d hd ε hε hεle
  have hd1' : d1 ≤ d := le_trans (le_max_left _ _) hd
  have hd2' : d2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd3' : d3 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdge2 : (2 : ℝ) ≤ d := by exact_mod_cast le_trans hd1 hd1'
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have hA : 0 ≤ rateA α d ε := by
    unfold rateA
    apply div_nonneg (Real.rpow_nonneg (by linarith) _)
    exact mul_nonneg (Real.rpow_nonneg hε.le _) hlog.le
  have hB : 0 ≤ rateB α d ε := by
    unfold rateB
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
  have hε1le : ε ≤ ε1 := le_trans hεle (min_le_left _ _)
  have hε2le : ε ≤ ε2 := le_trans hεle (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn, hach⟩ := H3 d hd3' ε hε (by linarith)
    refine ⟨n, ?_, hach⟩
    exact Nat.cast_le.mp (le_trans (by exact_mod_cast hn |>.trans (Nat.le_ceil _)) le_rfl)
  · intro n hn A
    have hm1 : min c1 c2 ≤ c1 := min_le_left _ _
    have hm2 : min c1 c2 ≤ c2 := min_le_right _ _
    have hm0 : 0 ≤ min c1 c2 := le_min hc1.le hc2.le
    by_cases hAB : rateB α d ε ≤ rateA α d ε
    · apply H1 d hd1' ε hε hε1le n _ A
      calc (n : ℝ) < min c1 c2 / 2 * (rateA α d ε + rateB α d ε) := hn
        _ ≤ min c1 c2 / 2 * (2 * rateA α d ε) := by gcongr; linarith
        _ = min c1 c2 * rateA α d ε := by ring
        _ ≤ c1 * rateA α d ε := by gcongr
    · push Not at hAB
      apply H2 d hd2' ε hε hε2le n _ A
      calc (n : ℝ) < min c1 c2 / 2 * (rateA α d ε + rateB α d ε) := hn
        _ ≤ min c1 c2 / 2 * (2 * rateB α d ε) := by gcongr; linarith
        _ = min c1 c2 * rateB α d ε := by ring
        _ ≤ c2 * rateB α d ε := by gcongr
