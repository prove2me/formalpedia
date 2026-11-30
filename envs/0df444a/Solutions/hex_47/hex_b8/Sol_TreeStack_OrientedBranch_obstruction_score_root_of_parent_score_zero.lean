-- Prove2me | solution 1 for TreeStack.OrientedBranch.obstruction_score_root_of_parent_score_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T23:00:22.266327+00:00
-- url     : https://prove2.me/submissions/5dfb60b6-d3d3-455d-8195-36c791e8af3f

import Mathlib
import Definitions.hex_85.hex_9a.Def_TreeStack_Estimator
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
import Definitions.hex_ff.hex_39.Def_TreeStack_Obstruction
import Theorems.hex_58.hex_26.Thm_TreeStack_OrientedBranch_obstructionHeight_leaf
import Theorems.hex_9b.hex_75.Thm_TreeStack_OrientedBranch_obstructionHeight_internal
import Theorems.hex_ff.hex_34.Thm_TreeStack_OrientedBranch_obstructionHeight_pos
import Theorems.hex_d4.hex_82.Thm_TreeStack_OrientedBranch_obstruction_branchMessage
import Theorems.hex_f0.hex_7c.Thm_TreeStack_OrientedBranch_score_eq_effectiveInput_add_reverse
import Theorems.hex_c6.hex_fc.Thm_TreeStack_OrientedBranch_effectiveInput_eq_zero_of_not_occupied
import Theorems.hex_95.hex_a2.Thm_TreeStack_F_eq_neg_odd_iff
import Theorems.hex_8d.hex_11.Thm_TreeStack_F_eq_nonneg_iff
import Theorems.hex_ff.hex_b1.Thm_TreeStack_F_three
import Theorems.hex_2b.hex_e7.Thm_TreeStack_F_two
import Theorems.hex_5e.hex_b1.Thm_TreeStack_MoveSignature_extend_count_same
import Theorems.hex_8a.hex_77.Thm_TreeStack_MoveSignature_incoming_zero
import Theorems.hex_5f.hex_46.Thm_TreeStack_MoveSignature_outgoing_zero
import Theorems.hex_bc.hex_70.Thm_TreeStack_MoveSignature_zero_count
import Theorems.hex_71.hex_e4.Thm_TreeStack_OrientedBranch_OccupiedChild_child_vertex
import Theorems.hex_bc.hex_04.Thm_TreeStack_OrientedBranch_boundaryParityWeight_parent
import Theorems.hex_ec.hex_22.Thm_TreeStack_OrientedBranch_branchMessage_eq_some_of_occupied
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
theorem _root_.solution
    (r : V) (B : OrientedBranch T)
    (hAway : r ∉ B.vertices)
    (hParent :
      score T (obstruction T r) B.parent = 0) :
    score T (obstruction T r) B.root = 0 := by
  classical
  let C : Configuration V := obstruction T r
  let R : OrientedBranch T := B.reverseBranch
  have hData := obstruction_branchMessage r B hAway
  have hOccB : B.Occupied C := by
    simpa [C] using hData.1
  have hMsgB :
      branchMessage C B =
        some (-(B.obstructionHeight : ℤ)) := by
    simpa [C] using hData.2
  have hFEff :
      F (B.effectiveInput C) =
        -(B.obstructionHeight : ℤ) := by
    have hDef :=
      branchMessage_eq_some_of_occupied C B hOccB
    rw [hMsgB] at hDef
    exact Option.some.inj hDef.symm
  have hParentDecomp :
      score T C B.parent =
        R.effectiveInput C +
          messageContribution (branchMessage C R.reverseBranch) := by
    simpa [R] using score_eq_effectiveInput_add_reverse C R
  have hRevRev : R.reverseBranch = B := by
    simp [R]
  have hParentC : score T C B.parent = 0 := by
    simpa [C] using hParent
  have hEffR :
      R.effectiveInput C = (B.obstructionHeight : ℤ) := by
    rw [hParentC, hRevRev, hMsgB] at hParentDecomp
    simp only [messageContribution_some] at hParentDecomp
    linarith
  have hOccR : R.Occupied C := by
    by_contra hEmpty
    have hZero :=
      effectiveInput_eq_zero_of_not_occupied C R hEmpty
    rw [hZero] at hEffR
    have hPos : 0 < (B.obstructionHeight : ℤ) := by
      exact_mod_cast B.obstructionHeight_pos
    linarith
  have hMsgR :
      branchMessage C R =
        some (F (B.obstructionHeight : ℤ)) := by
    rw [branchMessage_eq_some_of_occupied C R hOccR, hEffR]
  have hRootDecomp :=
    score_eq_effectiveInput_add_reverse C B
  change
    score T C B.root =
      B.effectiveInput C +
        messageContribution (branchMessage C R) at hRootDecomp
  rw [hMsgR] at hRootDecomp
  simp only [messageContribution_some] at hRootDecomp
  by_cases hLeaf : T.graph.degree B.root = 1
  · have hHeight : B.obstructionHeight = 1 :=
      B.obstructionHeight_leaf hLeaf
    have hFEff' :
        F (B.effectiveInput C) = -(2 * (0 : ℤ) + 1) := by
      simpa [hHeight] using hFEff
    have hInput :
        B.effectiveInput C = 1 := by
      exact
        (F_eq_neg_odd_iff (z := B.effectiveInput C) (r := (0 : ℤ))
          (by omega)).1 hFEff'
    rw [hHeight] at hRootDecomp
    norm_num [F] at hRootDecomp
    linarith
  · have hPosDegree : 0 < T.graph.degree B.root := by
      rw [T.graph.degree_pos_iff_exists_adj B.root]
      exact ⟨B.parent, B.adj⟩
    have hInternal : 1 < T.graph.degree B.root := by
      omega
    let H : ℕ :=
      ∑ v : V,
        if h : T.graph.Adj B.root v ∧ v ≠ B.parent then
          obstructionHeight
            (B.childBranch
              { vertex := v
                adj := h.1
                ne_parent := h.2 })
        else
          0
    have hHeight :
        B.obstructionHeight = 3 + 2 * H := by
      simpa [H] using B.obstructionHeight_internal hInternal
    have hFEff' :
        F (B.effectiveInput C) =
          -(2 * ((H : ℤ) + 1) + 1) := by
      rw [hHeight] at hFEff
      push_cast at hFEff
      linarith
    have hInput :
        B.effectiveInput C = -(H : ℤ) := by
      have hInv :=
        (F_eq_neg_odd_iff
          (z := B.effectiveInput C)
          (r := (H : ℤ) + 1) (by positivity)).1 hFEff'
      linarith
    have hFHeight :
        F (B.obstructionHeight : ℤ) = (H : ℤ) := by
      apply
        (F_eq_nonneg_iff
          (z := (B.obstructionHeight : ℤ))
          (k := (H : ℤ)) (by positivity)).2
      right
      rw [hHeight]
      push_cast
      ring
    rw [hFHeight, hInput] at hRootDecomp
    linarith
end TreeStack.OrientedBranch
