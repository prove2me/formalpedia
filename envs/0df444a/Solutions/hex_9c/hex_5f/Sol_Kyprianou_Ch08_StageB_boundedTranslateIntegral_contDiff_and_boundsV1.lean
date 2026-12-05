-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.boundedTranslateIntegral_contDiff_and_boundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:00.334177+00:00
-- url     : https://prove2.me/submissions/d61544ac-ed09-4fba-a7f6-95ac603fd67e

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_35.hex_0d.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_propertiesV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

private theorem boundedTranslateIntegral_hasDerivAtV1
    (H f f' : ℝ → ℝ) (C C' : ℝ) (hH : Integrable H volume) (hHm : Measurable H)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hC : ∀ x, ‖f x‖ ≤ C) (hC' : ∀ x, ‖f' x‖ ≤ C') (x : ℝ) :
    HasDerivAt (boundedTranslateIntegralV1 H f) (boundedTranslateIntegralV1 H f' x) x := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hm (g : ℝ → ℝ) (hg : Measurable g) (z : ℝ) :
      Measurable (fun t : ℝ => H t * g (z-t)) :=
    hHm.mul (hg.comp (measurable_const.sub measurable_id))
  have hd (z t : ℝ) : HasDerivAt (fun v : ℝ => H t * f (v-t)) (H t * f' (z-t)) z := by
    have hsub : HasDerivAt (fun v : ℝ => v-t) 1 z := (hasDerivAt_id z).sub_const t
    have hh : HasDerivAt (fun v : ℝ => f (v-t)) (f' (z-t)) z := by
      simpa only [Function.comp_def, mul_one] using (hf (z-t)).comp z hsub
    exact hh.const_mul (H t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := fun z t : ℝ => H t * f (z-t)) (F' := fun z t : ℝ => H t * f' (z-t))
    (s := univ) (bound := fun t : ℝ => ‖H t‖ * C')
    univ_mem (Eventually.of_forall fun z => (hm f hfc.measurable z).aestronglyMeasurable)
    ((boundedTranslateIntegral_propertiesV1 H f C hH hHm hfc hC).1 x)
    ((hm f' hf'.measurable x).aestronglyMeasurable)
    (Eventually.of_forall fun t z _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC' (z-t)) (norm_nonneg _))
    (hH.norm.mul_const C') (Eventually.of_forall fun t z _ => hd z t)).2


theorem solution
    (H f : ℝ → ℝ) (n : ℕ) (C : ℕ → ℝ)
    (hH : Integrable H volume) (hHm : Measurable H)
    (hf : ContDiff ℝ n f) (hC : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C j) :
    ContDiff ℝ n (boundedTranslateIntegralV1 H f) ∧
    ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (boundedTranslateIntegralV1 H f) x‖ ≤
      (∫ t : ℝ, ‖H t‖) * C j := by
  obtain ⟨hfc, hfd⟩ := contDiff_nat_iff_iteratedDeriv.mp hf
  have hD (j : ℕ) (hj : j < n) (x : ℝ) :
      HasDerivAt (boundedTranslateIntegralV1 H (iteratedDeriv j f))
        (boundedTranslateIntegralV1 H (iteratedDeriv (j+1) f) x) x := by
    apply boundedTranslateIntegral_hasDerivAtV1 H (iteratedDeriv j f)
      (iteratedDeriv (j+1) f) (C j) (C (j+1)) hH hHm _ (hfc _ hj) (hC _ hj.le) (hC _ hj)
    intro y
    simpa only [iteratedDeriv_succ] using (hfd _ hj y).hasDerivAt
  have hE (j : ℕ) (hj : j ≤ n) :
      iteratedDeriv j (boundedTranslateIntegralV1 H f) =
        boundedTranslateIntegralV1 H (iteratedDeriv j f) := by
    induction j with
    | zero => simp only [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hj)]
      exact funext (fun x => (hD j hj x).deriv)
  refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    rw [hE j hj]
    exact (boundedTranslateIntegral_propertiesV1 H (iteratedDeriv j f) (C j)
      hH hHm (hfc j hj) (hC j hj)).2.2
  · intro j hj
    rw [hE j hj.le]
    exact fun x => (hD j hj x).differentiableAt
  · intro j hj x
    rw [hE j hj]
    exact (boundedTranslateIntegral_propertiesV1 H (iteratedDeriv j f) (C j)
      hH hHm (hfc j hj) (hC j hj)).2.1 x


open Filter Set BigOperators
open scoped Topology ContDiff


