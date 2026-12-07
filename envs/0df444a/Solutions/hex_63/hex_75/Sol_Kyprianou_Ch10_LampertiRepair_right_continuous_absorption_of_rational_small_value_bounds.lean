-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_absorption_of_rational_small_value_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:45:14.438451+00:00
-- url     : https://prove2.me/submissions/eef122aa-18eb-4630-a92f-c942f855c247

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
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℝ≥0 → Ω → ℝ≥0∞) (hV : ∀ t, Measurable (V t))
    (hRC : ∀ᵐ w ∂P, ∀ t, Tendsto (fun u => V u w) (𝓝[Set.Ici t] t) (𝓝 (V t w)))
    (eps : ℚ → ℕ → ℝ≥0∞) (hE : ∀ q n, 0 < eps q n)
    (K : ℚ → ℕ → ℝ≥0∞) (hK : ∀ q, Tendsto (K q) atTop (𝓝 0))
    (F : ℚ → Ω → ℝ≥0∞) (hF : ∀ q, Measurable (F q))
    (hFpos : ∀ (q : ℚ) w, 0 < V (Real.toNNReal (q : ℝ)) w → 0 < F q w)
    (hBound : ∀ (q : ℚ) n,
      (P.withDensity (F q))
        (⋃ r : ℚ, {w | Real.toNNReal (r : ℝ) < Real.toNNReal (q : ℝ) ∧
          V (Real.toNNReal (r : ℝ)) w < eps q n}) ≤ K q n) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → V s w = 0 → V t w = 0 := by
  let A (q : ℚ) (n : ℕ) := ⋃ r : ℚ,
    {w | Real.toNNReal (r : ℝ) < Real.toNNReal (q : ℝ) ∧
      V (Real.toNNReal (r : ℝ)) w < eps q n}
  let B (q : ℚ) := ⋂ n : ℕ, A q n
  have hAm (q : ℚ) (n : ℕ) : MeasurableSet (A q n) :=
    MeasurableSet.iUnion fun r => by
      by_cases h : Real.toNNReal (r : ℝ) < Real.toNNReal (q : ℝ)
      · simpa only [h,true_and] using (measurableSet_lt (hV (Real.toNNReal (r : ℝ))) (measurable_const (a := eps q n)))
      · simpa only [h,false_and,Set.setOf_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set Ω))
  have hBm (q : ℚ) : MeasurableSet (B q) := MeasurableSet.iInter (hAm q)
  have hzero (q : ℚ) : P.withDensity (F q) (B q) = 0 := by
    apply le_antisymm _ zero_le
    exact ge_of_tendsto (hK q) (Eventually.of_forall fun n =>
      (measure_mono (iInter_subset (A q) n)).trans (hBound q n))
  have hAE (q : ℚ) : ∀ᵐ w ∂P, w ∈ B q → F q w = 0 := by
    have H := hzero q
    rw [withDensity_apply _ (hBm q)] at H
    exact (ae_restrict_iff' (hBm q)).mp
      ((lintegral_eq_zero_iff (hF q)).mp H)
  filter_upwards [hRC,ae_all_iff.mpr hAE] with w hRw hAw
  intro s t hst hs
  by_contra ht
  have hlt : s < t := lt_of_le_of_ne hst (fun h => ht (h ▸ hs))
  let v : ℝ≥0 → ℝ≥0∞ := fun r => V r w
  obtain ⟨q,htq,_,hq⟩ := right_observation_realizes_open_property v t (t+1)
    (lt_add_one t) (hRw t) (Ioi 0) isOpen_Ioi (pos_iff_ne_zero.mpr ht)
  have hmem : w ∈ B q := by
    apply mem_iInter.mpr
    intro n
    obtain ⟨r,_,hr,hε⟩ := right_observation_realizes_open_property v s
      (Real.toNNReal (q : ℝ)) (hlt.trans htq) (hRw s) (Iio (eps q n)) isOpen_Iio (by simpa [v,hs] using hE q n)
    exact mem_iUnion.mpr ⟨r,hr,hε⟩
  exact (hFpos q w hq).ne' (hAw q hmem)
