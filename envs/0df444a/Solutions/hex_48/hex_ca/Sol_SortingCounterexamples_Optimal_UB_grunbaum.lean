-- Prove2me | solution 1 for SortingCounterexamples.Optimal.UB.grunbaum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:59.884414+00:00
-- url     : https://prove2.me/submissions/9f000a65-e6f0-43e0-a17d-39cac5e2e484

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Theorems.hex_a9.hex_ff.Thm_SortingCounterexamples_Optimal_UB_grunbaum_1d
import Theorems.hex_36.hex_09.Thm_SortingCounterexamples_Optimal_UB_survival_log_concave

open MeasureTheory
open scoped ENNReal NNReal

open SortingCounterexamples.Optimal

theorem solution {n : ℕ} (p : (Fin n → ℝ) → ℝ) (hmeas : Measurable p)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ p) (hmass : ∫ x, p x = 1)
    (hint : Integrable (fun x => p x • x)) (a : Fin n → ℝ) (b : ℝ)
    (hc : b ≤ ∑ i, a i * (∫ x, p x • x) i) :
    Real.exp (-1) ≤ ∫ x in {x : Fin n → ℝ | b ≤ ∑ i, a i * x i}, p x := by
  have hp0 : ∀ x, 0 ≤ p x := fun x => hlc.1 x (Set.mem_univ _)
  have hpint : Integrable p := Integrable.of_integral_ne_zero (by rw [hmass]; norm_num)
  let pn : (Fin n → ℝ) → ℝ≥0 := fun x => ⟨p x, hp0 x⟩
  have hpn : Measurable pn := hmeas.subtype_mk
  have hpn_eq : ∀ x, ((pn x : ℝ≥0∞)) = ENNReal.ofReal (p x) := by
    intro x; exact (ENNReal.ofReal_eq_coe_nnreal (hp0 x)).symm
  let μp : Measure (Fin n → ℝ) := volume.withDensity (fun x => (pn x : ℝ≥0∞))
  let L : (Fin n → ℝ) → ℝ := fun x => ∑ i, a i * x i
  have hL : Measurable L := by
    apply Finset.measurable_sum; intro i _
    exact measurable_const.mul (measurable_pi_apply i)
  have hS : ∀ t : ℝ, MeasurableSet {x : Fin n → ℝ | t ≤ ∑ i, a i * x i} := fun t =>
    measurableSet_le measurable_const hL
  -- set masses
  have hset : ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      μp s = ENNReal.ofReal (∫ x in s, p x) := by
    intro s hs
    rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hpint.integrableOn
      (ae_of_all _ (fun x => hp0 x))]
    exact lintegral_congr (fun x => hpn_eq x)
  have hμp : IsProbabilityMeasure μp := by
    constructor
    rw [hset _ MeasurableSet.univ, Measure.restrict_univ, hmass, ENNReal.ofReal_one]
  let ν : Measure ℝ := μp.map L
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hL.aemeasurable
  have hνS : ∀ t : ℝ, ν (Set.Ici t) = ENNReal.ofReal (∫ x in {x : Fin n → ℝ | t ≤ ∑ i, a i * x i}, p x) := by
    intro t
    rw [Measure.map_apply hL measurableSet_Ici, ← hset _ (hS t)]
    rfl
  -- coordinates integrable
  have hcoord : ∀ i, Integrable (fun x : Fin n → ℝ => p x * x i) := by
    intro i
    have := hint.eval i
    simpa [smul_eq_mul] using this
  have hLint : Integrable (fun x => p x * L x) := by
    have : (fun x => p x * L x) = fun x => ∑ i, a i * (p x * x i) := by
      funext x; simp only [L, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this]
    exact integrable_finsetSum _ (fun i _ => (hcoord i).const_mul (a i))
  have hsm : ∀ x, pn x • L x = p x * L x := fun x => by rw [NNReal.smul_def]; rfl
  have hint_ν : Integrable (fun x : ℝ => x) ν := by
    change Integrable id (μp.map L)
    rw [integrable_map_measure aestronglyMeasurable_id hL.aemeasurable]
    show Integrable L μp
    rw [integrable_withDensity_iff_integrable_smul hpn]
    simp_rw [hsm]; exact hLint
  have hmean : ∫ x, x ∂ν = ∑ i, a i * (∫ x, p x • x) i := by
    change ∫ x, id x ∂(μp.map L) = _
    rw [integral_map hL.aemeasurable aestronglyMeasurable_id]
    show ∫ x, L x ∂μp = _
    rw [integral_withDensity_eq_integral_smul hpn]
    have e1 : (fun x => pn x • L x) = fun x => ∑ i, a i * (p x * x i) := by
      funext x; rw [hsm]; simp only [L, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e1, integral_finsetSum _ (fun i _ => (hcoord i).const_mul (a i))]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_const_mul, eval_integral (fun j => hint.eval j)]
    simp [smul_eq_mul]
  have hlcν : ConvexOptimization.LogConcaveOn Set.univ (fun t : ℝ => (ν (Set.Ici t)).toReal) := by
    have hsurv := UB.survival_log_concave p hmeas hlc hpint a
    have hf : (fun t : ℝ => (ν (Set.Ici t)).toReal) =
        (fun t : ℝ => ∫ x in {x : Fin n → ℝ | t ≤ ∑ i, a i * x i}, p x) := by
      funext t
      rw [hνS, ENNReal.toReal_ofReal (setIntegral_nonneg (hS t) (fun x _ => hp0 x))]
    rw [hf]; exact hsurv
  have key := UB.grunbaum_1d ν hint_ν hlcν
  rw [hmean] at key
  have hmono : ν (Set.Ici (∑ i, a i * (∫ x, p x • x) i)) ≤ ν (Set.Ici b) :=
    measure_mono (Set.Ici_subset_Ici.2 hc)
  have := key.trans hmono
  rw [hνS] at this
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (hS b) (fun x _ => hp0 x))).1 this
