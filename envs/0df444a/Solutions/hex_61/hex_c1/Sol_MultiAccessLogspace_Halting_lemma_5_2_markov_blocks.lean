-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_2_markov_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:18.742701+00:00
-- url     : https://prove2.me/submissions/18e5a7f1-8ce5-4439-9c39-2bf5dddb2c8d

import Mathlib
import Theorems.hex_26.hex_dd.Thm_MultiAccessLogspace_Halting_lemma_5_2_expected_blocks

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (q : ℝ≥0∞) (hq : ∀ i, P {ω | X i ω = true} = q) (hq0 : 0 < q)
    (N : Ω → ℕ∞) (hN : ∀ ω (n : ℕ), (n : ℕ∞) < N ω ↔ ∀ i < n, X i ω = false) :
    P {ω | 20 * q⁻¹ ≤ (N ω : ℝ≥0∞)} ≤ 20⁻¹ := by
  have hE := MultiAccessLogspace.Halting.lemma_5_2_expected_blocks P X hX hind q hq N hN
  classical
  have hrep : ∀ e : ℕ∞, (e : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < e then (1 : ℝ≥0∞) else 0 := by
    intro e
    induction e using ENat.recTopCoe with
    | top =>
      simp only [ENat.natCast_lt_top, if_true, ENat.toENNReal_top]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    | coe k =>
      rw [tsum_eq_sum (s := Finset.range k)]
      · simp only [Nat.cast_lt, ENat.toENNReal_coe]
        rw [Finset.sum_ite]
        have : (Finset.range k).filter (fun n => n < k) = Finset.range k := by
          ext n; simp
        simp [this]
      · intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        simp only [Nat.cast_lt]; rw [if_neg (by omega)]
  have hmeasS : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < N ω} := by
    intro n
    have : {ω | (n : ℕ∞) < N ω} = ⋂ i ∈ Finset.range n, X i ⁻¹' {false} := by
      ext ω; simp [hN]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun i _ => hX i (measurableSet_singleton _))
  have hNm : Measurable (fun ω => (N ω : ℝ≥0∞)) := by
    have : (fun ω => (N ω : ℝ≥0∞)) = fun ω => ∑' n : ℕ, Set.indicator {ω | (n : ℕ∞) < N ω} 1 ω := by
      funext ω; rw [hrep (N ω)]; congr 1; funext n; simp [Set.indicator]
    rw [this]
    exact Measurable.tsum (fun n => measurable_one.indicator (hmeasS n))
  have hq1 : q ≤ 1 := by rw [← hq 0]; exact prob_le_one
  have hqinv0 : q⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top hq1)
  have hqinvtop : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hq0.ne'
  calc P {ω | 20 * q⁻¹ ≤ (N ω : ℝ≥0∞)} ≤ (∫⁻ ω, (N ω : ℝ≥0∞) ∂P) / (20 * q⁻¹) :=
        meas_ge_le_lintegral_div hNm.aemeasurable (mul_ne_zero (by norm_num) hqinv0)
          (ENNReal.mul_ne_top (by norm_num) hqinvtop)
    _ = 20⁻¹ := by
        rw [hE, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, ENNReal.inv_mul_cancel hqinv0 hqinvtop, mul_one]
