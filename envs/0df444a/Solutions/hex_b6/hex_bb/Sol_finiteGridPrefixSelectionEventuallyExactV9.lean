-- Prove2me | solution 1 for finiteGridPrefixSelectionEventuallyExactV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:16:28.441997+00:00
-- url     : https://prove2.me/submissions/96f0c6d7-b9c9-43fe-8ac3-f944e5b10417

import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
open Filter Set Topology
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} (F : Finset E) (label : E → NNReal)
    (lower : Nat → E → NNReal) (width : Nat → NNReal)
    (hWidth : Tendsto width atTop (nhds 0))
    (hCell : ∀ n a, a ∈ F → lower n a < label a ∧ label a ≤ lower n a + width n)
    (t : NNReal) :
    ∀ᶠ n in atTop, ∀ a ∈ F, lower n a < t ↔ label a ≤ t := by
  have h (a : E) (ha : a ∈ F) : ∀ᶠ n in atTop, lower n a < t ↔ label a ≤ t := by
    by_cases ht : label a ≤ t
    · exact Eventually.of_forall (fun n => ⟨fun _ => ht,fun _ => (hCell n a ha).1.trans_le ht⟩)
    · have hpos : 0 < label a - t := tsub_pos_of_lt (lt_of_not_ge ht)
      have hh : ∀ᶠ n in atTop, width n < label a - t := hWidth.eventually (Iio_mem_nhds hpos)
      filter_upwards [hh] with n hn
      refine ⟨fun hsmall => ?_,fun h => (ht h).elim⟩
      have hu : t + width n < label a := by
        exact (lt_tsub_iff_right.mp hn).trans_eq' (add_comm _ _)
      exact False.elim ((hCell n a ha).2.not_gt ((add_lt_add_left hsmall (width n)).trans hu))
  exact (Filter.eventually_all_finset F).mpr h
