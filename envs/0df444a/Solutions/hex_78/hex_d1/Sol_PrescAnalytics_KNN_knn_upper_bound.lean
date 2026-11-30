-- Prove2me | solution 1 for PrescAnalytics.KNN.knn_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:55:05.725073+00:00
-- url     : https://prove2.me/submissions/485d8fd4-7e54-4eec-8d05-5a85d3bbf22f

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks
import Theorems.hex_a3.hex_f2.Thm_PrescAnalytics_KNN_condKernel_lebesgue_point
import Theorems.hex_19.hex_1c.Thm_PrescAnalytics_KNN_blkBad_summable_ae
import Theorems.hex_71.hex_a9.Thm_PrescAnalytics_KNN_blkGood_eventually
import Theorems.hex_99.hex_75.Thm_PrescAnalytics_KNN_blk_deterministic

open MeasureTheory ProbabilityTheory Filter Topology
open PrescAnalytics.KNN

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ i, P.map (S i) = μ)
    (C δ : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) :
    ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ N in atTop,
      weightedMean (knnWeight C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) g N
        ≤ (∫ y, g y ∂(μ.condKernel x)) + η := by
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with he
  have he0 : ∀ m, 0 < e m := fun m => by simp only [he]; positivity
  have hα : ∀ m, 1 < 1 + e m := fun m => by linarith [he0 m]
  have hsum : ∀ᵐ x ∂(μ.map Prod.fst), ∀ m : ℕ,
      Summable (fun j => blkBad μ g C δ (1 + e m) (e m) x j) :=
    ae_all_iff.2 fun m => blkBad_summable_ae μ C δ (1 + e m) (e m) hC hδ0 hδ1 (hα m) (he0 m)
      g hg_meas hg_nn hg_int
  filter_upwards [condKernel_lebesgue_point μ g hg_meas hg_nn hg_int, hsum] with x hx hxs
  obtain ⟨_, hpos, hlim⟩ := hx
  have hgood : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ j in atTop, BlkGood μ S g C δ (1 + e m) (e m) x j ω :=
    ae_all_iff.2 fun m => blkGood_eventually μ S hS_meas hS_indep hS_law C δ (1 + e m) (e m)
      hC hδ0 hδ1 (hα m) (he0 m) g hg_meas hg_nn hg_int x (hxs m)
  filter_upwards [hgood] with ω hω η hη
  set L := ∫ y, g y ∂(μ.condKernel x)
  set F : ℝ → ℝ := fun t => (1 + t) ^ 2 * (1 + t) * (1 + 2 * t) * (L + t) + (1 + t) * t with hF
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hF0 : F 0 = L := by simp [hF]
  have hte : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hFt : Tendsto (fun m => F (e m)) atTop (𝓝 L) := by
    have := (hFc.tendsto 0).comp hte; rwa [hF0] at this
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((tendsto_order.1 hFt).2 (L + η) (by linarith))
  have hm := hm m le_rfl
  filter_upwards [blk_deterministic μ S C δ (1 + e m) (e m) hC hδ0 hδ1 (hα m) (he0 m) g hg_meas
    hg_nn hg_int x L hpos hlim ω (hω m)] with N hN
  have : (1 + e m) ^ 2 * (1 + e m) * (1 + 2 * e m) * (L + e m) + (1 + e m) * e m < L + η := hm
  linarith
