-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.integralOfDominatedNonnegativeSeries
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T08:05:47.781131+00:00
-- url     : https://prove2.me/submissions/8ce80720-7a1e-4043-93f6-0381b087184b

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Omega I : Type} [MeasurableSpace Omega] [Countable I]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f : I → Omega → Real) (b : I → Real) (hb : Summable b)
    (hfm : ∀ i, Measurable (f i)) (hfn : ∀ i w, 0 ≤ f i w)
    (hbn : ∀ i, 0 ≤ b i) (hbound : ∀ i w, f i w ≤ b i) :
    (∀ i, Integrable (f i) P) ∧
    Summable (fun i => ∫ w, f i w ∂P) ∧
    (∫ w, ∑' i, f i w ∂P) = ∑' i, ∫ w, f i w ∂P := by
  have hi (i : I) : Integrable (f i) P :=
    (integrable_const (b i)).mono' (hfm i).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hfn i w)]; exact hbound i w)
  have he (i : I) : 0 ≤ (∫ w, f i w ∂P) ∧ (∫ w, f i w ∂P) ≤ b i := by
    refine ⟨integral_nonneg (hfn i),?_⟩
    calc
      (∫ w, f i w ∂P) ≤ ∫ _w, b i ∂P := integral_mono (hi i) (integrable_const _) (hbound i)
      _ = b i := by simp
  refine ⟨hi,Summable.of_nonneg_of_le (fun i => (he i).1) (fun i => (he i).2) hb,?_⟩
  apply integral_tsum (fun i => (hfm i).aestronglyMeasurable)
  have hle : (∑' i, ∫⁻ w, ‖f i w‖ₑ ∂P) ≤ ∑' i, ENNReal.ofReal (b i) := by
    apply ENNReal.tsum_le_tsum
    intro i
    calc
      (∫⁻ w, ‖f i w‖ₑ ∂P) ≤ ∫⁻ _w, ENNReal.ofReal (b i) ∂P := by
        apply lintegral_mono
        intro w
        change ‖f i w‖ₑ ≤ ENNReal.ofReal (b i)
        rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (hfn i w)]
        exact ENNReal.ofReal_le_ofReal (hbound i w)
      _ = ENNReal.ofReal (b i) := by simp
  rw [← ENNReal.ofReal_tsum_of_nonneg hbn hb] at hle
  exact ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top)
