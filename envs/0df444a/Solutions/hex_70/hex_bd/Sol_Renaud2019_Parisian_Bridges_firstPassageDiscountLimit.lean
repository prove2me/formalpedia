-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.firstPassageDiscountLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:58.045774+00:00
-- url     : https://prove2.me/submissions/d74292e7-b91b-47a8-9138-2772316d6730

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_6c.hex_a1.Thm_AvramDividend_Classical_levy_upperPassage_lt_filtration_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x b : ℝ) (hxb : x ≤ b) :
    Tendsto (fun r : ℝ => ∫⁻ ω, finiteDiscount r (firstUp L x b ω) ∂P)
      (𝓝[>] 0) (𝓝 (∫⁻ ω, finiteDiscount 0 (firstUp L x b ω) ∂P)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  let τ := firstUp L x b
  have hm : Measurable τ := by
    apply measurable_of_Iio
    intro t
    induction t using ENNReal.recTopCoe with
    | top =>
      have he : τ ⁻¹' Iio (⊤ : ℝ≥0∞) = ⋃ n : ℕ, τ ⁻¹' Iio (n : ℝ≥0∞) := by
        ext ω
        simp only [mem_preimage, mem_Iio, mem_iUnion]
        constructor
        · intro h
          obtain ⟨n, hn⟩ := exists_nat_gt (τ ω).toReal
          refine ⟨n, ?_⟩
          apply (ENNReal.toReal_lt_toReal h.ne (ENNReal.natCast_ne_top n)).mp
          simpa using hn
        · rintro ⟨n,hn⟩
          exact hn.trans_le le_top
      rw [he]
      apply MeasurableSet.iUnion
      intro n
      change MeasurableSet {ω | τ ω < (((n : ℝ≥0)) : ℝ≥0∞)}
      simpa only [τ, firstUp, if_pos hxb, twoSidedExitUpTimeCorrected] using
        (𝓕.le (n : ℝ≥0)) _ (levy_upperPassage_lt_filtration_measurable L (b-x) (n : ℝ≥0))
    | coe t =>
      change MeasurableSet {ω | τ ω < (t : ℝ≥0∞)}
      simpa only [τ, firstUp, if_pos hxb, twoSidedExitUpTimeCorrected] using
        (𝓕.le t) _ (levy_upperPassage_lt_filtration_measurable L (b-x) t)
  change Tendsto (fun r : ℝ => ∫⁻ ω, finiteDiscount r (τ ω) ∂P)
    (𝓝[>] 0) (𝓝 (∫⁻ ω, finiteDiscount 0 (τ ω) ∂P))
  apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
  · apply Eventually.of_forall
    intro r
    unfold finiteDiscount
    exact measurable_const.ite (measurableSet_eq_fun hm measurable_const)
      (((measurable_const.mul hm.ennreal_toReal).exp).ennreal_ofReal)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply Eventually.of_forall
    intro ω
    change 0 < r at hr
    unfold finiteDiscount
    split
    · exact zero_le
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ENNReal.toReal_nonneg))
  · simp
  · apply Eventually.of_forall
    intro ω
    unfold finiteDiscount
    by_cases h : τ ω = ⊤
    · simp [h]
    · simp only [if_neg h]
      have hc : Continuous (fun r : ℝ => ENNReal.ofReal (Real.exp (-r*(τ ω).toReal))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
