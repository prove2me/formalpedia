-- Prove2me | solution 1 for CPDNetworks.Unknown.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:33:16.941341+00:00
-- url     : https://prove2.me/submissions/dcce56cd-7207-41c3-8eca-212cadec9a56

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm
import Definitions.hex_17.hex_1d.Def_CPDNetworks_Unknown_Setting
import Theorems.hex_f3.hex_a7.Thm_CPDNetworks_Unknown_lemma_5
import Theorems.hex_c4.hex_e7.Thm_CPDNetworks_Unknown_lemma_6
import Theorems.hex_6d.hex_69.Thm_CPDNetworks_Unknown_lemma_12

open scoped Matrix
open HighDimProb.RandomMatrices

open CPDNetworks.Unknown in
theorem solution : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ Cε C : ℝ, 0 < Cε ∧
    ∀ (n T : ℕ) (ω α β R : ℝ), 1 ≤ n → 2 ≤ T → 0 ≤ ω →
      0 < α → α < 1 → 0 < β → β < 1 →
      4 * (1 + ε) * Real.sqrt (6 * ω / T) +
          C / Real.sqrt T * Real.log (4 * n * Real.logb 2 T / min α β) ≤ R →
      CPDNetworks.Lower.typeI (n := n) (T := T) ω (testGrid (thrGrid ε Cε ω α n T)) ≤ α ∧
      CPDNetworks.Lower.typeII (n := n) (T := T) (DT T) ω R (testGrid (thrGrid ε Cε ω α n T)) ≤ β := by
  intro ε hε hε2
  obtain ⟨Cε, hCε, hNC⟩ := CPDNetworks.Unknown.lemma_12 ε hε hε2
  refine ⟨Cε, 2 * Real.sqrt 3 * Cε, hCε, ?_⟩
  intro n T ω α β R hn hT hω hα hα1 hβ hβ1 hR
  refine ⟨CPDNetworks.Unknown.lemma_5 ε Cε hε hε2 hNC n T ω α hn hT hω hα hα1,
    CPDNetworks.Unknown.lemma_6 ε Cε hε hε2 hNC n T ω α β R hn hT hω hα hα1 hβ hβ1 ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogb : 1 ≤ Real.logb 2 T := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hT0]
    simp only [Real.rpow_one]
    exact_mod_cast hT
  have hm0 : 0 < min α β := lt_min hα hβ
  set L := Real.log (4 * n * Real.logb 2 T / min α β) with hL
  have hLα : Real.log (4 * n * Real.logb 2 T / α) ≤ L := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hm0 (min_le_left _ _)
  have hLβ : Real.log (2 * n / β) ≤ L := by
    apply Real.log_le_log (by positivity)
    have h1 : 2 * (n : ℝ) / β ≤ 4 * n * Real.logb 2 T / β :=
      div_le_div_of_nonneg_right (by nlinarith) hβ.le
    have h2 : 4 * n * Real.logb 2 T / β ≤ 4 * n * Real.logb 2 T / min α β :=
      div_le_div_of_nonneg_left (by positivity) hm0 (min_le_right _ _)
    linarith
  have e1 : Real.sqrt (6 * ω / T) = Real.sqrt 6 * Real.sqrt (ω / T) := by
    rw [← Real.sqrt_mul (by norm_num)]; ring_nf
  have hk : 0 ≤ Real.sqrt 3 * Cε / Real.sqrt T := by positivity
  have h2 : Real.sqrt 3 * Cε / Real.sqrt T *
      (Real.log (4 * n * Real.logb 2 T / α) + Real.log (2 * n / β)) ≤
      2 * Real.sqrt 3 * Cε / Real.sqrt T * L := by
    have := mul_le_mul_of_nonneg_left (add_le_add hLα hLβ) hk
    calc _ ≤ Real.sqrt 3 * Cε / Real.sqrt T * (L + L) := this
      _ = 2 * Real.sqrt 3 * Cε / Real.sqrt T * L := by ring
  rw [e1] at hR
  linarith
