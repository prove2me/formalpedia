-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.maxflow_eq_mincut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:32.070011+00:00
-- url     : https://prove2.me/submissions/b04ed487-9911-42df-8a9c-37562a4efe8d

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
public import Theorems.hex_c6.hex_aa.Thm_Contrib_MaxFlowMinCut_saturated_cut_value
public import Theorems.hex_db.hex_ae.Thm_Contrib_MaxFlowMinCut_reachable_saturates
public import Theorems.hex_b2.hex_d9.Thm_Contrib_MaxFlowMinCut_max_flow_exists
public import Theorems.hex_81.hex_30.Thm_Contrib_MaxFlowMinCut_t_not_reachable_of_max
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution (Net : Network N) :
    ∃ (F : Flow Net) (C : Cut Net), F.value = C.capacity := by
  obtain ⟨F, hmax⟩ := max_flow_exists Net
  have ht : Net.t ∉ reachableSet F := t_not_reachable_of_max F hmax
  have hs : Net.s ∈ reachableSet F := by
    rw [mem_reachableSet]; exact Relation.ReflTransGen.refl
  refine ⟨F, ⟨reachableSet F, hs, ht⟩, ?_⟩
  exact saturated_cut_value F (reachableSet F) hs ht
    (fun u hu v hv => reachable_saturates F hu hv)
end Contrib.MaxFlowMinCut
