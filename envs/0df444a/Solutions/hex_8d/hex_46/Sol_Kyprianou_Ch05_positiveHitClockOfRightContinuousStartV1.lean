-- Prove2me | solution 1 for Kyprianou.Ch05.positiveHitClockOfRightContinuousStartV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:31:57.289623+00:00
-- url     : https://prove2.me/submissions/62d256b6-468e-4f5c-8717-1d8b47713cd8

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.ENNReal.Operations
open Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A right-continuous path starting at zero cannot hit a nonzero
level arbitrarily close to its start. -/
theorem solution (f : ℝ≥0 → ℝ) (hf : ContinuousWithinAt f (Ici 0) 0)
    (h0 : f 0 = 0) (x : ℝ) (hx : x ≠ 0) :
    0 < sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | 0 < t ∧ f t = x}) := by
  have hne : f 0 ≠ x := by rw [h0]; exact Ne.symm hx
  have ht : Tendsto f (𝓝 (0 : ℝ≥0)) (𝓝 (f 0)) := by
    have he : Ici (0 : ℝ≥0) = univ := eq_univ_of_forall fun t => (show 0 ≤ t from zero_le)
    rw [he, continuousWithinAt_univ] at hf
    exact hf.tendsto
  have he : ∀ᶠ t : ℝ≥0 in 𝓝 0, f t ≠ x :=
    ht (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp he
  let r : ℝ≥0 := Real.toNNReal ε
  have hr : 0 < r := Real.toNNReal_pos.mpr hε
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) (le_sInf ?_)
  rintro _ ⟨t, ht, rfl⟩
  apply ENNReal.coe_le_coe.mpr
  by_contra hn
  have hlt : t < r := lt_of_not_ge hn
  have hd : dist t 0 < ε := by
    have he : (r : ℝ) = ε := Real.coe_toNNReal _ hε.le
    have hlt' : (t : ℝ) < (r : ℝ) := by exact_mod_cast hlt
    simpa [NNReal.dist_eq, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2), he] using hlt' 
  exact hε' hd ht.2
