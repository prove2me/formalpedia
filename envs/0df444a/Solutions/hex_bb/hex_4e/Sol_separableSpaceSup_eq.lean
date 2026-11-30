-- Prove2me | solution 1 for separableSpaceSup_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:26.256266+00:00
-- url     : https://prove2.me/submissions/2101713b-b424-4042-851f-c0dcce8fe4a8

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Theorems.hex_0f.hex_18.Thm_sSup_eq_closure_sSup
import Theorems.hex_cf.hex_d8.Thm_closure_range_eq_closure_denseSeq

set_option autoImplicit false
universe u v
open TopologicalSpace
theorem _root_.solution {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {f : X → E} (hf : Continuous f) (hf' : BddAbove (Set.range f)) :
  ⨆ x : X, f x = ⨆ i : Nat, f (denseSeq X i) := by
  calc
    _ = sSup (closure (Set.range f)) := by
      exact sSup_eq_closure_sSup (Set.range_nonempty f) hf'
    _ = sSup (closure (Set.range (f ∘ denseSeq X))) := by
      rw [closure_range_eq_closure_denseSeq hf]
    _ = sSup (Set.range (f ∘ denseSeq X)) := by
      have hf'' : BddAbove (Set.range (f ∘ denseSeq X)) := by
        rw [Set.range_comp f (denseSeq X)]
        have := Set.image_subset_range f (Set.range (denseSeq X))
        exact BddAbove.mono this hf'
      exact (sSup_eq_closure_sSup (Set.range_nonempty (f ∘ denseSeq X)) hf'').symm
