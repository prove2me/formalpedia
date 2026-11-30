-- Prove2me | solution 1 for CaiZhuInfo.Matrix.average_error_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:24.537944+00:00
-- url     : https://prove2.me/submissions/27ddb2df-53f1-4e03-8e8c-0dc7904141d6

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_RERR
open CaiZhuInfo.Matrix

theorem law_le {X Y Z : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) :
    (P.executionLaw μ) {ω | P.outputVar ω ≠ f ω.1.1 ω.1.2} ≤
      ∑ w : X × Y, μ w * P.coinsLaw {c | P.output w.1 w.2 c ≠ f w.1 w.2} := by
  have hS : {ω : P.Sample | P.outputVar ω ≠ f ω.1.1 ω.1.2} ⊆
      ⋃ w ∈ (Finset.univ : Finset (X × Y)),
        ({w} : Set (X × Y)) ×ˢ {c | P.output w.1 w.2 c ≠ f w.1 w.2} := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, exists_true_left]
    exact ⟨ω.1, rfl, hω⟩
  haveI : IsProbabilityMeasure P.coinsLaw := by unfold Protocol.coinsLaw; infer_instance
  refine (measure_mono hS).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine Finset.sum_le_sum fun w _ => ?_
  unfold Protocol.executionLaw
  rw [Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end CZ_RERR

open CaiZhuInfo.Matrix in
theorem solution {X Y Z : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) (ε : ℝ)
    (h : ∀ x y, P.pointwiseError f x y ≤ ε) :
    P.averageError μ f ≤ ε := by
  obtain ⟨w0, -⟩ := μ.support_nonempty
  have hε : 0 ≤ ε := le_trans ENNReal.toReal_nonneg (h w0.1 w0.2)
  haveI : IsProbabilityMeasure P.coinsLaw := by unfold Protocol.coinsLaw; infer_instance
  have hle := CZ_RERR.law_le P μ f
  have hfin : ∀ w : X × Y, μ w * P.coinsLaw {c | P.output w.1 w.2 c ≠ f w.1 w.2} ≠ ∞ :=
    fun w => ENNReal.mul_ne_top (PMF.apply_ne_top μ w) (measure_ne_top _ _)
  unfold Protocol.averageError
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun w _ => hfin w) hle).trans ?_
  rw [ENNReal.toReal_sum fun w _ => hfin w]
  have hsum : ∑ w : X × Y, (μ w).toReal = 1 := by
    have h1 : ∑ w : X × Y, μ w = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]
    rw [← ENNReal.toReal_sum fun w _ => PMF.apply_ne_top μ w, h1]
    simp
  calc ∑ w : X × Y, (μ w * P.coinsLaw {c | P.output w.1 w.2 c ≠ f w.1 w.2}).toReal
      ≤ ∑ w : X × Y, (μ w).toReal * ε := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [ENNReal.toReal_mul]
        exact mul_le_mul_of_nonneg_left (h w.1 w.2) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]
