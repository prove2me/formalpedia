-- Prove2me | solution 1 for PrescAnalytics.KNN.knn_ae_swap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:24:27.428337+00:00
-- url     : https://prove2.me/submissions/f9fe81dd-d26a-4e36-8018-d17bfe5ef16f

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology

namespace PrescAnalytics.KNN.Aux_knn_ae_swap
open PrescAnalytics.KNN

variable {Ω : Type*} [MeasurableSpace Ω] {dx dy : ℕ}

theorem measurable_knnRank
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (N i : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin dx) × Ω =>
      knnRank (fun j => (S j q.2).1) q.1 N i) := by
  have hd : ∀ j, Measurable (fun q : EuclideanSpace ℝ (Fin dx) × Ω => dist q.1 (S j q.2).1) :=
    fun j => measurable_fst.dist ((measurable_fst.comp (hS_meas j)).comp measurable_snd)
  unfold knnRank
  simp_rw [Finset.card_filter]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  refine MeasurableSet.union (measurableSet_lt (hd j) (hd i)) ?_
  refine MeasurableSet.inter (measurableSet_eq_fun (hd j) (hd i)) ?_
  exact MeasurableSet.const _

theorem measurable_knnWeight (C δ : ℝ)
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (N i : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin dx) × Ω =>
      knnWeight C δ (fun j => (S j q.2).1) q.1 N i) := by
  unfold knnWeight knnWeightK
  refine Measurable.ite ?_ measurable_const measurable_const
  unfold IsKNN
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurable_knnRank S hS_meas N i (MeasurableSet.of_discrete (s := {n : ℕ | n < kSeq C δ N}))

theorem measurable_knnMean (C δ : ℝ)
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i))
    (h : EuclideanSpace ℝ (Fin dy) → ℝ) (hh_meas : Measurable h) (N : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin dx) × Ω =>
      weightedMean (knnWeight C δ (fun i => (S i q.2).1) q.1) (fun i => (S i q.2).2) h N) := by
  unfold weightedMean
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (measurable_knnWeight C δ S hS_meas N i).mul
    (hh_meas.comp ((measurable_snd.comp (hS_meas i)).comp measurable_snd))

end PrescAnalytics.KNN.Aux_knn_ae_swap

open PrescAnalytics.KNN PrescAnalytics.KNN.Aux_knn_ae_swap

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (C δ : ℝ)
    (h : EuclideanSpace ℝ (Fin dy) → ℝ) (hh_meas : Measurable h)
    (H : ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ ω ∂P,
      Tendsto (fun N => weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
        atTop (𝓝 (∫ y, h y ∂(μ.condKernel x)))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
      Tendsto (fun N => weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) h N)
        atTop (𝓝 (∫ y, h y ∂(μ.condKernel x))) := by
  have hg : Measurable (fun q : EuclideanSpace ℝ (Fin dx) × Ω => ∫ y, h y ∂(μ.condKernel q.1)) :=
    ((hh_meas.stronglyMeasurable.integral_kernel (κ := μ.condKernel)).measurable).comp
      measurable_fst
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin dx) × Ω |
      Tendsto (fun N => weightedMean (knnWeight C δ (fun i => (S i q.2).1) q.1)
        (fun i => (S i q.2).2) h N) atTop (𝓝 (∫ y, h y ∂(μ.condKernel q.1)))} :=
    measurableSet_tendsto_fun (fun N => measurable_knnMean C δ S hS_meas h hh_meas N) hg
  exact (Measure.ae_ae_comm (μ := μ.map Prod.fst) (ν := P) hset).1 H
