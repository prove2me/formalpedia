-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.t_not_reachable_of_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:02.501043+00:00
-- url     : https://prove2.me/submissions/ce63883a-8220-410c-b903-fe01b128dcc7

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_4d.hex_62.Thm_Contrib_MaxFlowMinCut_augEdges_exists
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {Net : Network N} (F : Flow Net)
    (hmax : ∀ F' : Flow Net, F'.value ≤ F.value) :
    Net.t ∉ reachableSet F := by
  rw [mem_reachableSet]
  intro hreach
  obtain ⟨P, δ, hδ, hres, hanti, hbal⟩ := augEdges_exists F hreach
  -- the augmenting push, skew by construction
  set push : N → N → ℝ :=
    fun u v => δ * ((if (u, v) ∈ P then 1 else 0) - (if (v, u) ∈ P then 1 else 0)) with hpush
  have push_skew : ∀ u v, push u v = - push v u := by
    intro u v; simp only [hpush]; ring
  -- row sums of the push follow the degree balance
  have hrowsum : ∀ u, ∑ v, push u v
      = δ * ((if u = Net.s then 1 else 0) - (if u = Net.t then 1 else 0)) := by
    intro u
    simp only [hpush]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_sub_distrib]
    exact hbal u
  -- the augmented flow
  have cap' : ∀ u v, F.f u v + push u v ≤ Net.cap u v := by
    intro u v
    simp only [hpush]
    by_cases huv : (u, v) ∈ P
    · have hvu : (v, u) ∉ P := hanti u v huv
      simp only [huv, hvu, ite_true, ite_false]
      have := hres (u, v) huv
      simp only at this
      linarith
    · have hle : F.f u v ≤ Net.cap u v := F.capacitated u v
      by_cases hvu : (v, u) ∈ P
      · simp only [huv, hvu, ite_true, ite_false]; nlinarith [hδ]
      · simp only [huv, hvu, ite_false]; linarith
  have cons' : ∀ u, u ≠ Net.s → u ≠ Net.t → ∑ v, (F.f u v + push u v) = 0 := by
    intro u hus hut
    rw [Finset.sum_add_distrib, F.conserved u hus hut, hrowsum u]
    simp [hus, hut]
  let F' : Flow Net :=
    { f := fun u v => F.f u v + push u v
      skew := by intro u v; rw [F.skew u v, push_skew u v]; ring
      capacitated := cap'
      conserved := cons' }
  -- value strictly increases by δ
  have hval : F'.value = F.value + δ := by
    change ∑ v, (F.f Net.s v + push Net.s v) = F.value + δ
    rw [Finset.sum_add_distrib, hrowsum Net.s, if_pos rfl, if_neg Net.st]
    simp only [Flow.value]
    ring
  have := hmax F'
  rw [hval] at this
  linarith
end Contrib.MaxFlowMinCut
