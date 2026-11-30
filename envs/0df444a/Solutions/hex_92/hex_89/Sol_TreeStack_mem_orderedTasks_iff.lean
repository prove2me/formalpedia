-- Prove2me | solution 1 for TreeStack.mem_orderedTasks_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:31:48.581038+00:00
-- url     : https://prove2.me/submissions/ff5bef3a-5287-4038-95bd-923f77638cdb

import Mathlib
import Definitions.hex_dc.hex_4c.Def_TreeStack_PebblingMove
import Definitions.hex_d4.hex_8e.Def_TreeStack_Message
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Theorems.hex_bc.hex_70.Thm_TreeStack_MoveSignature_zero_count
import Theorems.hex_8a.hex_77.Thm_TreeStack_MoveSignature_incoming_zero
import Theorems.hex_5f.hex_46.Thm_TreeStack_MoveSignature_outgoing_zero
import Theorems.hex_5e.hex_b1.Thm_TreeStack_MoveSignature_extend_count_same
import Theorems.hex_ff.hex_b1.Thm_TreeStack_F_three
import Theorems.hex_2b.hex_e7.Thm_TreeStack_F_two
import Theorems.hex_e8.hex_5d.Thm_TreeStack_OrientedBranch_childBranch_parent
import Theorems.hex_80.hex_d8.Thm_TreeStack_OrientedBranch_childBranch_root
import Theorems.hex_92.hex_e1.Thm_TreeStack_OrientedBranch_messageContribution_empty
import Theorems.hex_df.hex_9c.Thm_TreeStack_OrientedBranch_messageContribution_some
import Theorems.hex_91.hex_f5.Thm_TreeStack_OrientedBranch_root_mem_vertices
import Theorems.hex_f4.hex_b9.Thm_TreeStack_OrientedBranch_root_ne_parent
import Theorems.hex_74.hex_94.Thm_TreeStack_empty_ne_integer_zero
import Theorems.hex_6b.hex_dd.Thm_TreeStack_mass_oneOn
import Theorems.hex_7d.hex_6e.Thm_TreeStack_mem_support_iff
import Theorems.hex_ec.hex_eb.Thm_TreeStack_oneOn_apply
attribute [local simp] TreeStack.F_three
attribute [local simp] TreeStack.F_two
attribute [local simp] TreeStack.OrientedBranch.childBranch_parent
attribute [local simp] TreeStack.OrientedBranch.childBranch_root
attribute [local simp] TreeStack.OrientedBranch.messageContribution_empty
attribute [local simp] TreeStack.OrientedBranch.messageContribution_some
attribute [local simp] TreeStack.OrientedBranch.root_mem_vertices
attribute [local simp] TreeStack.OrientedBranch.root_ne_parent
attribute [local simp] TreeStack.empty_ne_integer_zero
attribute [local simp] TreeStack.mass_oneOn
attribute [local simp] TreeStack.mem_support_iff
attribute [local simp] TreeStack.oneOn_apply


attribute [local simp] TreeStack.MoveSignature.zero_count
attribute [local simp] TreeStack.MoveSignature.incoming_zero
attribute [local simp] TreeStack.MoveSignature.outgoing_zero
attribute [local simp] TreeStack.MoveSignature.extend_count_same

set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {α : Type*}
namespace TreeStack
theorem _root_.solution (gain : α → ℤ) (tasks : List α) (t : α) :
    t ∈ orderedTasks gain tasks ↔ t ∈ tasks := by
  constructor
  · intro ht
    simp only [orderedTasks, List.mem_append] at ht
    rcases ht with ht | ht
    · have hpos : t ∈ tasks ∧ 0 < gain t := by
        simpa [positiveTasks] using ht
      exact hpos.1
    · rcases ht with ht | ht
      · have hzero : t ∈ tasks ∧ gain t = 0 := by
          simpa [zeroTasks] using ht
        exact hzero.1
      · have hneg : t ∈ tasks ∧ gain t < 0 := by
          simpa [negativeTasks] using ht
        exact hneg.1
  · intro ht
    by_cases hp : 0 < gain t
    · have : t ∈ positiveTasks gain tasks := by
        simpa [positiveTasks, ht, hp]
      exact by
        simp only [orderedTasks, List.mem_append]
        exact Or.inl this
    · by_cases hz : gain t = 0
      · have : t ∈ zeroTasks gain tasks := by
          simpa [zeroTasks, ht, hz]
        exact by
          simp only [orderedTasks, List.mem_append]
          exact Or.inr (Or.inl this)
      · have hn : gain t < 0 := by omega
        have : t ∈ negativeTasks gain tasks := by
          simpa [negativeTasks, ht, hn]
        exact by
          simp only [orderedTasks, List.mem_append]
          exact Or.inr (Or.inr this)
end TreeStack
