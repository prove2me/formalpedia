-- Prove2me | solution 1 for TreeStack.OrientedBranch.sum_dite_children
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:58:03.301989+00:00
-- url     : https://prove2.me/submissions/cb3e7946-3603-4dfa-8012-bb6be9bfdec3

import Mathlib
import Definitions.hex_85.hex_9a.Def_TreeStack_Estimator
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
import Definitions.hex_ff.hex_39.Def_TreeStack_Obstruction
import Theorems.hex_ff.hex_b1.Thm_TreeStack_F_three
import Theorems.hex_2b.hex_e7.Thm_TreeStack_F_two
import Theorems.hex_5e.hex_b1.Thm_TreeStack_MoveSignature_extend_count_same
import Theorems.hex_8a.hex_77.Thm_TreeStack_MoveSignature_incoming_zero
import Theorems.hex_5f.hex_46.Thm_TreeStack_MoveSignature_outgoing_zero
import Theorems.hex_bc.hex_70.Thm_TreeStack_MoveSignature_zero_count
import Theorems.hex_0b.hex_24.Thm_TreeStack_OrientedBranch_Child_eq_of_vertex_eq
import Theorems.hex_71.hex_e4.Thm_TreeStack_OrientedBranch_OccupiedChild_child_vertex
import Theorems.hex_bc.hex_04.Thm_TreeStack_OrientedBranch_boundaryParityWeight_parent
import Theorems.hex_aa.hex_2d.Thm_TreeStack_OrientedBranch_carrier_erase_parent
import Theorems.hex_e8.hex_5d.Thm_TreeStack_OrientedBranch_childBranch_parent
import Theorems.hex_80.hex_d8.Thm_TreeStack_OrientedBranch_childBranch_root
import Theorems.hex_8c.hex_ac.Thm_TreeStack_OrientedBranch_mem_occupiedChildTasks
import Theorems.hex_92.hex_e1.Thm_TreeStack_OrientedBranch_messageContribution_empty
import Theorems.hex_df.hex_9c.Thm_TreeStack_OrientedBranch_messageContribution_some
import Theorems.hex_b1.hex_2a.Thm_TreeStack_OrientedBranch_parent_mem_carrier
import Theorems.hex_d5.hex_2f.Thm_TreeStack_OrientedBranch_root_mem_carrier
import Theorems.hex_91.hex_f5.Thm_TreeStack_OrientedBranch_root_mem_vertices
import Theorems.hex_f4.hex_b9.Thm_TreeStack_OrientedBranch_root_ne_parent
import Theorems.hex_ef.hex_a8.Thm_TreeStack_OrientedBranch_withBoundary_of_mem_vertices
import Theorems.hex_69.hex_ec.Thm_TreeStack_OrientedBranch_withBoundary_parent
import Theorems.hex_63.hex_cf.Thm_TreeStack_OrientedBranch_withBoundary_self
import Theorems.hex_af.hex_1e.Thm_TreeStack_RootTask_branch_parent
import Theorems.hex_e3.hex_98.Thm_TreeStack_RootTask_branch_root
import Theorems.hex_74.hex_94.Thm_TreeStack_empty_ne_integer_zero
import Theorems.hex_1b.hex_c0.Thm_TreeStack_incidentBranch_parent
import Theorems.hex_22.hex_6c.Thm_TreeStack_incidentBranch_root
import Theorems.hex_6b.hex_dd.Thm_TreeStack_mass_oneOn
import Theorems.hex_e9.hex_ad.Thm_TreeStack_mem_rootTasks
import Theorems.hex_7d.hex_6e.Thm_TreeStack_mem_support_iff
import Theorems.hex_ec.hex_eb.Thm_TreeStack_oneOn_apply
attribute [local simp] TreeStack.F_three
attribute [local simp] TreeStack.F_two
attribute [local simp] TreeStack.MoveSignature.extend_count_same
attribute [local simp] TreeStack.MoveSignature.incoming_zero
attribute [local simp] TreeStack.MoveSignature.outgoing_zero
attribute [local simp] TreeStack.MoveSignature.zero_count
attribute [local simp] TreeStack.OrientedBranch.OccupiedChild.child_vertex
attribute [local simp] TreeStack.OrientedBranch.boundaryParityWeight_parent
attribute [local simp] TreeStack.OrientedBranch.carrier_erase_parent
attribute [local simp] TreeStack.OrientedBranch.childBranch_parent
attribute [local simp] TreeStack.OrientedBranch.childBranch_root
attribute [local simp] TreeStack.OrientedBranch.mem_occupiedChildTasks
attribute [local simp] TreeStack.OrientedBranch.messageContribution_empty
attribute [local simp] TreeStack.OrientedBranch.messageContribution_some
attribute [local simp] TreeStack.OrientedBranch.parent_mem_carrier
attribute [local simp] TreeStack.OrientedBranch.root_mem_carrier
attribute [local simp] TreeStack.OrientedBranch.root_mem_vertices
attribute [local simp] TreeStack.OrientedBranch.root_ne_parent
attribute [local simp] TreeStack.OrientedBranch.withBoundary_of_mem_vertices
attribute [local simp] TreeStack.OrientedBranch.withBoundary_parent
attribute [local simp] TreeStack.OrientedBranch.withBoundary_self
attribute [local simp] TreeStack.RootTask.branch_parent
attribute [local simp] TreeStack.RootTask.branch_root
attribute [local simp] TreeStack.empty_ne_integer_zero
attribute [local simp] TreeStack.incidentBranch_parent
attribute [local simp] TreeStack.incidentBranch_root
attribute [local simp] TreeStack.mass_oneOn
attribute [local simp] TreeStack.mem_rootTasks
attribute [local simp] TreeStack.mem_support_iff
attribute [local simp] TreeStack.oneOn_apply



set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
open TreeStack.OrientedBranch
namespace TreeStack.OrientedBranch
theorem _root_.solution {M : Type*} [AddCommMonoid M]
    (B : OrientedBranch T) (f : B.Child → M) :
    (∑ v : V,
      if h : T.graph.Adj B.root v ∧ v ≠ B.parent then
        f { vertex := v, adj := h.1, ne_parent := h.2 }
      else
        0) =
      ∑ c : B.Child, f c := by
  classical
  let term : V → M := fun v =>
    if h : T.graph.Adj B.root v ∧ v ≠ B.parent then
      f { vertex := v, adj := h.1, ne_parent := h.2 }
    else
      0
  have hrestrict :
      (∑ v ∈ B.childFinset, term v) =
        ∑ v : V, term v := by
    apply Finset.sum_subset (Finset.subset_univ B.childFinset)
    intro v hvUniv hvNot
    have hnot :
        ¬ (T.graph.Adj B.root v ∧ v ≠ B.parent) := by
      intro h
      exact hvNot ((B.mem_childFinset v).2 h)
    simp [term, hnot]
  rw [← hrestrict]
  change
    (∑ v ∈ B.childFinset, term v) =
      ∑ c ∈ (Finset.univ : Finset B.Child), f c
  apply Finset.sum_bij
    (fun v hv =>
      { vertex := v
        adj := ((B.mem_childFinset v).1 hv).1
        ne_parent := ((B.mem_childFinset v).1 hv).2 })
  · intro v hv
    exact Finset.mem_univ _
  · intro v₁ hv₁ v₂ hv₂ hEq
    exact congrArg Child.vertex hEq
  · intro c hc
    refine ⟨c.vertex, ?_, ?_⟩
    · exact (B.mem_childFinset c.vertex).2 ⟨c.adj, c.ne_parent⟩
    · apply Child.eq_of_vertex_eq
      rfl
  · intro v hv
    have h := (B.mem_childFinset v).1 hv
    simp [term, h]
end TreeStack.OrientedBranch
