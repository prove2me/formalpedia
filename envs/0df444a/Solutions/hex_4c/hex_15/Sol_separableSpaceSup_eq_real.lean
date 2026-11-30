-- Prove2me | solution 1 for separableSpaceSup_eq_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:49.960949+00:00
-- url     : https://prove2.me/submissions/9f00c348-d8de-448b-96a3-454757cb6a68

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Theorems.hex_cf.hex_d8.Thm_closure_range_eq_closure_denseSeq
import Theorems.hex_bb.hex_4e.Thm_separableSpaceSup_eq

set_option autoImplicit false
universe u v
open TopologicalSpace
theorem _root_.solution {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  {f : X → ℝ} (hf : Continuous f) :
  ⨆ x : X, f x = ⨆ i : Nat, f (denseSeq X i) := by
  if bdd : BddAbove (Set.range f) then
    exact separableSpaceSup_eq hf bdd
  else
    have : ¬ (BddAbove (Set.range (f ∘ (denseSeq X)))) := by
      intro h
      have : BddAbove (closure (Set.range (f ∘ (denseSeq X)))) := bddAbove_closure.mpr h
      rw [←closure_range_eq_closure_denseSeq hf] at this
      exact bdd <| bddAbove_closure.mp this
    calc
      _ = 0 := Real.iSup_of_not_bddAbove bdd
      _ = _ := (Real.iSup_of_not_bddAbove this).symm
