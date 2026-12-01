-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.max_flow_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:02.024684+00:00
-- url     : https://prove2.me/submissions/02f47519-5ea2-4c50-88a9-dbb31426a3af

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
public import Theorems.hex_f8.hex_97.Thm_Contrib_MaxFlowMinCut_flowSet_isClosed
public import Theorems.hex_07.hex_27.Thm_Contrib_MaxFlowMinCut_flowSet_isBounded
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution (Net : Network N) :
    ∃ F : Flow Net, ∀ F' : Flow Net, F'.value ≤ F.value := by
  have hcompact : IsCompact (FlowSet Net) :=
    Metric.isCompact_of_isClosed_isBounded (flowSet_isClosed Net) (flowSet_isBounded Net)
  have hne : (FlowSet Net).Nonempty := by
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro u v; simp
    · intro u v; simpa using Net.capNonneg u v
    · intro u _ _; simp
  have hcont : ContinuousOn (fun g : N → N → ℝ => ∑ v, g Net.s v) (FlowSet Net) :=
    (continuous_finsetSum Finset.univ fun v _ =>
      (continuous_apply v).comp (continuous_apply Net.s)).continuousOn
  obtain ⟨g, hg, hmax⟩ := hcompact.exists_isMaxOn hne hcont
  refine ⟨⟨g, hg.1, hg.2.1, hg.2.2⟩, ?_⟩
  intro F'
  exact hmax (show F'.f ∈ FlowSet Net from ⟨F'.skew, F'.capacitated, F'.conserved⟩)
end Contrib.MaxFlowMinCut
