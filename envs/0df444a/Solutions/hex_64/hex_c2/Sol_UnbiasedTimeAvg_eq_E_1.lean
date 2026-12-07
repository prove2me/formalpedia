-- Prove2me | solution 1 for UnbiasedTimeAvg.eq_E_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:40:06.399886+00:00
-- url     : https://prove2.me/submissions/bf3a6356-d442-4b96-b7ee-9093aac8b550

import Mathlib
import Definitions.hex_b4.hex_22.Def_UnbiasedTimeAvg_ChainModel
import Definitions.hex_54.hex_07.Def_UnbiasedTimeAvg_AssumptionA1
import Definitions.hex_9c.hex_ea.Def_UnbiasedTimeAvg_nuBar
import Definitions.hex_39.hex_73.Def_UnbiasedTimeAvg_timeAvgEstimator
import Theorems.hex_86.hex_0d.Thm_UnbiasedTimeAvg_lemma_2_1

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

theorem solution
    {Ω F F' : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace F']
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℤ → Ω → F'} {g : F → F' → F} {f : F → ℝ}
    {x₀ : F} (hM : ChainModel P U g f x₀) {ν : ℕ → ℝ} (hA1 : AssumptionA1 P U g f x₀ ν)
    (b k : ℕ) (hk : 1 ≤ k) (hb : 2 * b ≤ k) :
    Real.sqrt (variance (timeAvgEstimator g x₀ U f b k) P)
      ≤ 5 * Real.sqrt 2 * nuBar ν 0 / Real.sqrt k := by
  set m : ℕ := k - b
  have hbk : b ≤ k := by omega
  have hm_pos : 0 < m := by omega
  have hbm : b + m = k := by omega
  have hm_cast : (m : ℝ) = (k : ℝ) - (b : ℝ) := by
    rw [Nat.cast_sub hbk]
  have hfn : timeAvgEstimator g x₀ U f b k =
      fun ω => (1 / (m : ℝ)) * ∑ i ∈ Finset.Ico b (b + m), f (coupledChain g x₀ U i 0 ω) := by
    funext ω
    simp only [timeAvgEstimator, hbm, hm_cast]
  rw [hfn]
  have h21 := lemma_2_1 hM hA1 b m hm_pos
  have hnu_nonneg : 0 ≤ nuBar ν 0 := tsum_nonneg fun _ => Real.sqrt_nonneg _
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_le_2m : (k : ℝ) ≤ 2 * (m : ℝ) := by
    have : k ≤ 2 * m := by omega
    exact_mod_cast this
  have hsqrt_le : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hk_le_2m
  have hdiv_le : 5 * nuBar ν 0 / Real.sqrt m ≤ 5 * Real.sqrt 2 * nuBar ν 0 / Real.sqrt k := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hm_pos_r) (Real.sqrt_pos.mpr hk_pos_r)]
    have hmul : 5 * nuBar ν 0 * Real.sqrt k ≤ 5 * nuBar ν 0 * (Real.sqrt 2 * Real.sqrt m) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
    linarith
  exact h21.trans hdiv_le
