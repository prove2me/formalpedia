-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.lower_exit_terminal_nonpositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:20:38.667735+00:00
-- url     : https://prove2.me/submissions/2dadd698-099c-4db3-a3fd-b64c273738ea

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (t : ℝ≥0)
    (hr : ContinuousWithinAt f (Ici t) t)
    (ht : (t : ℝ≥0∞) = sInf {r : ℝ≥0∞ | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) = r ∧ f u < 0}) :
    f t ≤ 0 := by
  by_contra! h
  have hn : {u : ℝ≥0 | 0 < f u} ∈ 𝓝[≥] t := hr.tendsto (Ioi_mem_nhds h)
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hn
  have H : sInf {r : ℝ≥0∞ | ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) = r ∧ f u < 0} <
      (b : ℝ≥0∞) := by
    rw [← ht]
    exact WithTop.coe_lt_coe.mpr hb
  obtain ⟨_,⟨u,_,rfl,hu⟩,hub⟩ := sInf_lt_iff.mp H
  have htu : t ≤ u := by
    apply ENNReal.coe_le_coe.mp
    rw [ht]
    exact sInf_le ⟨u,by assumption,rfl,hu⟩
  have hpos := hsub ⟨htu,WithTop.coe_lt_coe.mp hub⟩
  exact (not_lt_of_ge hpos.le) hu
