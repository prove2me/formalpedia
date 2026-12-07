-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_paths_eq_of_rational_observations
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:45:37.760759+00:00
-- url     : https://prove2.me/submissions/b00e2202-a837-47e7-8e5c-c6c545637dbe

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem right_observation_realizes_open_property
    {α : Type*} [TopologicalSpace α] (f : ℝ≥0 → α) (s b : ℝ≥0)
    (hs : s < b) (hR : Tendsto f (𝓝[Set.Ici s] s) (𝓝 (f s)))
    (U : Set α) (hU : IsOpen U) (hf : f s ∈ U) :
    ∃ r : ℚ, s < Real.toNNReal (r : ℝ) ∧ Real.toNNReal (r : ℝ) < b ∧
        f (Real.toNNReal (r : ℝ)) ∈ U := by
  have E := (hR.eventually (hU.mem_nhds hf)).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hs))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp E
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ)+d by linarith)
  let r := Real.toNNReal (q : ℝ)
  have hR' : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (s.coe_nonneg.trans hq.le)
  have hsr : s < r := by rw [← NNReal.coe_lt_coe,hR']; exact hq
  have hdist : r ∈ Metric.ball s d := by
    rw [Metric.mem_ball,NNReal.dist_eq,hR',abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  obtain ⟨hUr,hrb⟩ := hball ⟨hdist,hsr.le⟩
  exact ⟨q,hsr,hrb,hUr⟩

theorem solution
    {α : Type*} [TopologicalSpace α] [T2Space α]
    (f g : ℝ≥0 → α)
    (hf : ∀ t, Tendsto f (𝓝[Set.Ici t] t) (𝓝 (f t)))
    (hg : ∀ t, Tendsto g (𝓝[Set.Ici t] t) (𝓝 (g t)))
    (hEq : ∀ q : ℚ, f (Real.toNNReal (q : ℝ)) = g (Real.toNNReal (q : ℝ))) :
    f = g := by
  funext t
  by_contra ht
  let U := (diagonal α)ᶜ
  have hU : IsOpen U := isClosed_diagonal.isOpen_compl
  have hObs : (f t,g t) ∈ U := ht
  obtain ⟨q,_,_,hq⟩ := right_observation_realizes_open_property
    (fun s => (f s,g s)) t (t+1) (lt_add_one t)
    ((hf t).prodMk_nhds (hg t)) U hU hObs
  exact hq (hEq q)
