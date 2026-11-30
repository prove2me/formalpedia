-- Prove2me | solution 1 for Kyprianou.Ch06.rationalPathInfimumMeasurableLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:00:40.448867+00:00
-- url     : https://prove2.me/submissions/80e5519e-6997-4f71-b8ba-dcf68265b49f

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- The infimum of a bounded-below right-continuous path is determined by rational observations. -/
theorem solution :
    let g : (NNReal → ℝ) → ℝ := fun f => ⨅ q : ℚ, f ((q:ℝ).toNNReal)
    Measurable g ∧
    ∀ f : NNReal → ℝ, BddBelow (range f) →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, g f ≤ f t := by
  dsimp only
  let g : (NNReal → ℝ) → ℝ := fun f => ⨅ q : ℚ, f ((q:ℝ).toNNReal)
  change Measurable g ∧ _
  refine ⟨Measurable.iInf (fun q : ℚ => measurable_pi_apply ((q:ℝ).toNNReal)),?_⟩
  intro f hf hr t
  have hbound : BddBelow (range (fun q : ℚ => f ((q:ℝ).toNNReal))) := by
    apply hf.mono
    rintro _ ⟨q,rfl⟩
    exact ⟨_,rfl⟩
  have hq (r : ℚ) : g f ≤ f ((r:ℝ).toNNReal) := ciInf_le hbound r
  change g f ≤ f t
  by_contra! ht
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp (hr t) (g f - f t) (sub_pos.mpr ht)
  obtain ⟨r,hrt,hrd⟩ := exists_rat_btwn (show (t:ℝ) < (t:ℝ)+δ by linarith)
  let u := (r:ℝ).toNNReal
  have hu : (u:ℝ) = (r:ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hrt.le)
  have hut : t ≤ u := by exact_mod_cast (show (t:ℝ) ≤ (u:ℝ) by rw [hu]; exact hrt.le)
  have hd : dist u t < δ := by
    rw [NNReal.dist_eq,hu,abs_of_pos (sub_pos.mpr hrt)]
    linarith
  have hdist := hc (show u ∈ Ici t from hut) hd
  rw [Real.dist_eq] at hdist
  have hh := (abs_lt.mp hdist).2
  have hqu : g f ≤ f u := hq r
  linarith
