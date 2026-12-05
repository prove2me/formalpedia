-- Prove2me | solution 1 for SingleFactorPricing.LogBound.personalizedProfit_split
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:24:12.781512+00:00
-- url     : https://prove2.me/submissions/b65c9a2e-e4ac-4e1e-b4f3-12e5a8930d46

import Mathlib
import Definitions.hex_54.hex_8a.Def_SingleFactorPricing_LogBound_personalizedProfit
import Definitions.hex_f1.hex_c4.Def_SingleFactorPricing_LogBound_filteredDemand
import Definitions.hex_de.hex_0e.Def_SingleFactorPricing_LogBound_priceRatios
import Definitions.hex_89.hex_47.Def_SingleFactorPricing_LogBound_filterIndicator

open MeasureTheory

namespace SingleFactorPricing.LogBound.PEI

lemma ind_eq {N T : Type*} (f : N → ℝ) (pbar : T → N → ℝ) (t : T) (i : N) (q : ℝ) :
    filterIndicator f pbar t i q = (Set.Iic (pbar t i / f i)).indicator 1 q := by
  simp [filterIndicator, Set.indicator, Set.mem_Iic]

lemma integrableOn_ind (r : ℝ) :
    IntegrableOn ((Set.Iic r).indicator (1 : ℝ → ℝ)) (Set.Ioi 0) := by
  refine (integrable_indicator_iff measurableSet_Iic).2 ?_
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]
  simp

lemma integral_ind {r : ℝ} (hr : 0 < r) :
    ∫ q in Set.Ioi (0 : ℝ), (Set.Iic r).indicator (1 : ℝ → ℝ) q = r := by
  rw [integral_indicator_one measurableSet_Iic, Measure.real,
    Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)]
  ring

lemma typeProfit_eq_integral' {N T : Type*} [Fintype N] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ)
    (pbar : T → N → ℝ) (t : T) (hf : ∀ i, 0 < f i) (hp : ∀ i, 0 < pbar t i) :
    IntegrableOn (typeFilteredDemand d f pbar t) (Set.Ioi 0) ∧
      typeProfit d t (pbar t) = ∫ q in Set.Ioi (0 : ℝ), typeFilteredDemand d f pbar t q := by
  have hfun : typeFilteredDemand d f pbar t = fun q => ∑ i, f i * d t (pbar t) i *
      (Set.Iic (pbar t i / f i)).indicator (1 : ℝ → ℝ) q := by
    funext q; simp only [typeFilteredDemand, ind_eq]
  have hi : ∀ i, IntegrableOn (fun q => f i * d t (pbar t) i *
      (Set.Iic (pbar t i / f i)).indicator (1 : ℝ → ℝ) q) (Set.Ioi 0) :=
    fun i => (integrableOn_ind _).const_mul _
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact integrable_finsetSum _ fun i _ => hi i
  · rw [hfun, integral_finsetSum _ fun i _ => hi i]
    unfold typeProfit
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_ind (div_pos (hp i) (hf i))]
    field_simp [(hf i).ne']

lemma personalizedProfit_eq_integral' {N T : Type*} [Fintype N] [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ)
    (pbar : T → N → ℝ) (hf : ∀ i, 0 < f i) (hp : ∀ t i, 0 < pbar t i)
    (hmeas : ∀ i, Measurable fun t => pbar t i)
    (hint : ∀ i, Integrable (fun t => d t (pbar t) i) μ)
    (hbdd : BddAbove (priceRatios f pbar)) :
    IntegrableOn (filteredDemand μ d f pbar) (Set.Ioi 0) ∧
      personalizedProfit μ d pbar = ∫ q in Set.Ioi (0 : ℝ), filteredDemand μ d f pbar q := by
  obtain ⟨B, hB⟩ := hbdd
  have hrB : ∀ t i, pbar t i / f i ≤ B := fun t i => hB ⟨(t, i), rfl⟩
  set ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hF : Integrable (fun p : T × ℝ => typeFilteredDemand d f pbar p.1 p.2) (μ.prod ν) := by
    unfold typeFilteredDemand
    refine integrable_finsetSum _ fun i _ => ?_
    have hg : Integrable (fun p : T × ℝ => |f i * d p.1 (pbar p.1) i| *
        (Set.Iic B).indicator (1 : ℝ → ℝ) p.2) (μ.prod ν) :=
      ((hint i).const_mul (f i)).abs.mul_prod (integrableOn_ind B)
    refine hg.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine (((hint i).aestronglyMeasurable.const_mul (f i)).comp_fst).mul ?_
      refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite (measurableSet_le measurable_snd
        (((hmeas i).comp measurable_fst).div_const _)) measurable_const measurable_const
    · simp only [filterIndicator]
      split_ifs with h
      · have : p.2 ∈ Set.Iic B := le_trans h (hrB _ _)
        simp [this]
      · simp only [mul_zero, norm_zero]
        exact mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  refine ⟨hF.integral_prod_right, ?_⟩
  unfold personalizedProfit filteredDemand
  calc ∫ t, typeProfit d t (pbar t) ∂μ
      = ∫ t, ∫ q, typeFilteredDemand d f pbar t q ∂ν ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun t =>
          (typeProfit_eq_integral' d f pbar t hf (hp t)).2)
    _ = ∫ q, ∫ t, typeFilteredDemand d f pbar t q ∂μ ∂ν := integral_integral_swap hF

end SingleFactorPricing.LogBound.PEI

open SingleFactorPricing.LogBound SingleFactorPricing.LogBound.PEI in
theorem solution {N T : Type*} [Fintype N] [Nonempty N] [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (d : T → (N → ℝ) → N → ℝ) (f : N → ℝ)
    (pbar : T → N → ℝ) (qmin qmax : ℝ) (hf : ∀ i, 0 < f i) (hp : ∀ t i, 0 < pbar t i)
    (hmeas : ∀ i, Measurable fun t => pbar t i)
    (hint : ∀ i, Integrable (fun t => d t (pbar t) i) μ)
    (hqmin : 0 < qmin) (hglb : IsGLB (priceRatios f pbar) qmin)
    (hlub : IsLUB (priceRatios f pbar) qmax) :
    (∀ t i q, q ∈ Set.Icc 0 qmin → filterIndicator f pbar t i q = 1) ∧
      (∀ t i q, qmax < q → filterIndicator f pbar t i q = 0) ∧
      personalizedProfit μ d pbar =
        qmin * filteredDemand μ d f pbar qmin + ∫ q in qmin..qmax, filteredDemand μ d f pbar q := by
  have hlo : ∀ t i, qmin ≤ pbar t i / f i := fun t i => hglb.1 ⟨(t, i), rfl⟩
  have hhi : ∀ t i, pbar t i / f i ≤ qmax := fun t i => hlub.1 ⟨(t, i), rfl⟩
  have h1 : ∀ t i q, q ∈ Set.Icc 0 qmin → filterIndicator f pbar t i q = 1 := fun t i q hq => by
    simp [filterIndicator, le_trans hq.2 (hlo t i)]
  have h2 : ∀ t i q, qmax < q → filterIndicator f pbar t i q = 0 := fun t i q hq => by
    simp [filterIndicator, not_le.2 (lt_of_le_of_lt (hhi t i) hq)]
  refine ⟨h1, h2, ?_⟩
  have hne : (priceRatios f pbar).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hglb
    have := hglb.2 (show qmin + 1 ∈ lowerBounds (∅ : Set ℝ) by simp)
    linarith
  have hle : qmin ≤ qmax := by
    obtain ⟨x, hx⟩ := hne
    exact le_trans (hglb.1 hx) (hlub.1 hx)
  obtain ⟨hI, hR⟩ := personalizedProfit_eq_integral' μ d f pbar hf hp hmeas hint ⟨qmax, hlub.1⟩
  have hzero : ∀ q, qmax < q → filteredDemand μ d f pbar q = 0 := fun q hq => by
    simp [filteredDemand, typeFilteredDemand, h2 _ _ q hq]
  have hconst : ∀ q ∈ Set.Icc 0 qmin,
      filteredDemand μ d f pbar q = filteredDemand μ d f pbar qmin := fun q hq => by
    simp only [filteredDemand, typeFilteredDemand, h1 _ _ q hq,
      h1 _ _ qmin ⟨hqmin.le, le_rfl⟩]
  have hII : IntervalIntegrable (filteredDemand μ d f pbar) volume 0 qmax :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hqmin.le.trans hle)).2
      (hI.mono_set Set.Ioc_subset_Ioi_self)
  have hq0 : 0 ≤ qmax := hqmin.le.trans hle
  have hA : IntervalIntegrable (filteredDemand μ d f pbar) volume 0 qmin := by
    refine hII.mono_set ?_
    rw [Set.uIcc_of_le hqmin.le, Set.uIcc_of_le hq0]
    exact Set.Icc_subset_Icc_right hle
  have hB : IntervalIntegrable (filteredDemand μ d f pbar) volume qmin qmax := by
    refine hII.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le hq0]
    exact Set.Icc_subset_Icc_left hqmin.le
  rw [hR, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc (0 : ℝ) qmax ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self)
      (fun q hq => hzero q (not_le.1 fun h => hq.2 ⟨hq.1, h⟩)),
    ← intervalIntegral.integral_of_le (hqmin.le.trans hle),
    ← intervalIntegral.integral_add_adjacent_intervals hA hB]
  congr 1
  rw [intervalIntegral.integral_congr (g := fun _ => filteredDemand μ d f pbar qmin)
    (fun q hq => by rw [Set.uIcc_of_le hqmin.le] at hq; exact hconst q hq)]
  simp
