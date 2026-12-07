-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.finite_strict_lower_inf_right_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:17:31.008596+00:00
-- url     : https://prove2.me/submissions/9ec45129-fbdd-4980-a83a-0cc1f3cad598

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology

theorem solution (f : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t) (b : ℝ)
    (hFin : sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b} ≠ ⊤) :
    f (sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b}).toNNReal ≤ b := by
  let S := {t : ℝ≥0∞ | t ≠ ⊤ ∧ 0 < t ∧ f t.toNNReal < b}
  let U := ENNReal.toNNReal '' S
  let r : ℝ≥0 := (sInf S).toNNReal
  have hS : S.Nonempty := by
    by_contra h
    apply hFin
    change sInf S = ⊤
    rw [Set.not_nonempty_iff_eq_empty.mp h,sInf_empty]
  have hr : r = sInf U := ENNReal.toNNReal_sInf S (fun _ hw => hw.1)
  have hc : r ∈ closure U := by
    rw [hr]
    exact csInf_mem_closure (hS.image _) (OrderBot.bddBelow _)
  letI : (nhdsWithin r U).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hI : U ⊆ Ici r := by
    rintro u ⟨t,ht,rfl⟩
    exact ENNReal.coe_le_coe.mp (by
      rw [ENNReal.coe_toNNReal hFin,ENNReal.coe_toNNReal ht.1]
      exact sInf_le ht)
  have hF : ∀ᶠ u in nhdsWithin r U, f u ≤ b := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨t,ht,rfl⟩ := hu
    exact ht.2.2.le
  exact le_of_tendsto ((hR r).mono_left (nhdsWithin_mono _ hI)) hF

