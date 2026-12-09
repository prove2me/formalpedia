-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.discountedCumulativeOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:59.332614+00:00
-- url     : https://prove2.me/submissions/d15b298d-4e8a-42a4-84e3-d3a8dbc2e988

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_f1.hex_81.Thm_Renaud2019_Parisian_Bridges_exponentialThresholdUpperTail

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

theorem solution (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (q : ℝ) (hq : 0 ≤ q) (h : ∀ t ≥ 0, μ (Icc 0 t) ≤ ν (Icc 0 t)) :
    (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂μ) ≤
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂ν := by
  by_cases hq0 : q = 0
  · subst q
    simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one]
    have hu : (⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ)) = Ici 0 := by
      ext t
      simp only [mem_iUnion, mem_Icc, mem_Ici]
      constructor
      · rintro ⟨_,ht,_⟩
        exact ht
      · intro ht
        obtain ⟨n,hn⟩ := exists_nat_ge t
        exact ⟨n,ht,hn⟩
    have hm : Monotone (fun n : ℕ => Icc (0 : ℝ) (n : ℝ)) :=
      fun _ _ hab => Icc_subset_Icc_right (Nat.cast_le.mpr hab)
    rw [← hu, hm.measure_iUnion, hm.measure_iUnion]
    exact iSup_mono (fun n => h n (Nat.cast_nonneg n))
  · have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hpos
    have hF (ξ : Measure ℝ) [SFinite ξ] :
        (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂ξ) =
          ∫⁻ e, ξ (Icc 0 e) ∂expMeasure q := by
      let S : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ w.1 ≤ w.2}
      have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
      let H (t e : ℝ) : ℝ≥0∞ := S.indicator 1 (t,e)
      have hH : Measurable (Function.uncurry H) := measurable_const.indicator hS
      calc
        _ = ∫⁻ t, ∫⁻ e, H t e ∂expMeasure q ∂ξ := by
          rw [← lintegral_indicator measurableSet_Ici]
          apply lintegral_congr
          intro t
          by_cases ht : 0 ≤ t
          · have hE : (fun e => H t e) = (Ici t).indicator (1 : ℝ → ℝ≥0∞) := by
              funext e; simp [H,S,Set.indicator,ht]
            rw [Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), hE,
              lintegral_indicator_one measurableSet_Ici]
            exact (Renaud2019.Parisian.Bridges.exponentialThresholdUpperTail q t hpos ht).2.symm
          · have hE : (fun e => H t e) = fun _ => 0 := by
              funext e; simp [H,S,ht]
            rw [Set.indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht), hE, lintegral_zero]
        _ = ∫⁻ e, ∫⁻ t, H t e ∂ξ ∂expMeasure q :=
          lintegral_lintegral_swap hH.aemeasurable
        _ = _ := by
          apply lintegral_congr
          intro e
          have hE : (fun t => H t e) = (Icc 0 e).indicator (1 : ℝ → ℝ≥0∞) := by
            funext t; rfl
          rw [hE, lintegral_indicator_one measurableSet_Icc]
    rw [hF μ, hF ν]
    apply lintegral_mono
    intro e
    by_cases he : 0 ≤ e
    · exact h e he
    · simp [Icc_eq_empty he]
