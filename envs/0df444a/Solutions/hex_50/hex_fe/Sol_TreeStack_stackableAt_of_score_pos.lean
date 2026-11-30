-- Prove2me | solution 1 for TreeStack.stackableAt_of_score_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:59:36.677987+00:00
-- url     : https://prove2.me/submissions/5bce2be6-70d7-40f2-a649-ce93b1d743b3

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
import Theorems.hex_22.hex_6c.Thm_TreeStack_incidentBranch_root
import Theorems.hex_1b.hex_c0.Thm_TreeStack_incidentBranch_parent
import Theorems.hex_e3.hex_98.Thm_TreeStack_RootTask_branch_root
import Theorems.hex_af.hex_1e.Thm_TreeStack_RootTask_branch_parent
import Theorems.hex_e9.hex_ad.Thm_TreeStack_mem_rootTasks
import Theorems.hex_2d.hex_4b.Thm_TreeStack_taskGainSum_rootTasks
import Theorems.hex_ca.hex_08.Thm_TreeStack_executeAllRootTasks
import Theorems.hex_ff.hex_b1.Thm_TreeStack_F_three
import Theorems.hex_2b.hex_e7.Thm_TreeStack_F_two
import Theorems.hex_5e.hex_b1.Thm_TreeStack_MoveSignature_extend_count_same
import Theorems.hex_8a.hex_77.Thm_TreeStack_MoveSignature_incoming_zero
import Theorems.hex_5f.hex_46.Thm_TreeStack_MoveSignature_outgoing_zero
import Theorems.hex_bc.hex_70.Thm_TreeStack_MoveSignature_zero_count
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
import Theorems.hex_74.hex_94.Thm_TreeStack_empty_ne_integer_zero
import Theorems.hex_6b.hex_dd.Thm_TreeStack_mass_oneOn
import Theorems.hex_7d.hex_6e.Thm_TreeStack_mem_support_iff
import Theorems.hex_ec.hex_eb.Thm_TreeStack_oneOn_apply
import Theorems.hex_fc.hex_e2.Thm_TreeStack_orderedTasks_safe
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
attribute [local simp] TreeStack.empty_ne_integer_zero
attribute [local simp] TreeStack.mass_oneOn
attribute [local simp] TreeStack.mem_support_iff
attribute [local simp] TreeStack.oneOn_apply


attribute [local simp] TreeStack.incidentBranch_root
attribute [local simp] TreeStack.incidentBranch_parent
attribute [local simp] TreeStack.RootTask.branch_root
attribute [local simp] TreeStack.RootTask.branch_parent
attribute [local simp] TreeStack.mem_rootTasks

set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
namespace TreeStack
theorem _root_.solution
    [DecidableEq V]
    (T : FiniteTree V) (C : Configuration V) (r : V)
    (hScore : 0 < score T C r) :
    StackableAt T.graph C r := by
  classical
  have hSafe :
      TaskScheduleSafe
        (fun t : RootTask T C r => t.gain)
        (C r : ℤ)
        (orderedTasks
          (fun t : RootTask T C r => t.gain)
          (rootTasks T C r)) := by
    apply orderedTasks_safe
    · positivity
    · rw [taskGainSum_rootTasks]
      simpa [score] using hScore
  rcases executeAllRootTasks T C r hSafe with
    ⟨D, hReach, hRoot, hOffRoot⟩
  refine ⟨D, hReach, ?_⟩
  constructor
  · have hPosZ : 0 < (D r : ℤ) := by
      rw [hRoot]
      exact hScore
    exact_mod_cast hPosZ
  · exact hOffRoot
end TreeStack
