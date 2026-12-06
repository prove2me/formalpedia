-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.finiteWeakContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:29:36.286568+00:00
-- url     : https://prove2.me/submissions/8ba5efc9-ce29-4164-b6bd-e2fea90f69f7

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
open Filter Set
open scoped NNReal Topology

/-- First weak crossing of a right-continuous path is attained whenever finite. -/
theorem solution
    (f : ℝ≥0 → ℝ) (a : ℝ) (t : ℝ≥0)
    (hrc : ContinuousWithinAt f (Ici t) t)
    (ht : sInf {T : WithTop ℝ≥0 | ∃ u : ℝ≥0, a ≤ f u ∧ T = (u : WithTop ℝ≥0)}
      = (t : WithTop ℝ≥0)) : a ≤ f t := by
  by_contra! ht'
  have hev : f ⁻¹' Iio a ∈ 𝓝[≥] t := hrc (Iio_mem_nhds ht')
  obtain ⟨b, htb, hb⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hB : (b : WithTop ℝ≥0) ≤
      sInf {T : WithTop ℝ≥0 | ∃ u : ℝ≥0, a ≤ f u ∧ T = (u : WithTop ℝ≥0)} := by
    apply le_sInf
    rintro _ ⟨u, hu, rfl⟩
    have htu : (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) := by
      rw [← ht]
      exact sInf_le ⟨u, hu, rfl⟩
    apply WithTop.coe_le_coe.mpr
    contrapose! hu
    exact hb ⟨WithTop.coe_le_coe.mp htu, hu⟩
  rw [ht, WithTop.coe_le_coe] at hB
  exact (not_le_of_gt htb) hB

