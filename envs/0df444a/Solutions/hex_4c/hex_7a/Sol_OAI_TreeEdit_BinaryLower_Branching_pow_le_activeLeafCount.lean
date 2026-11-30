-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.Branching.pow_le_activeLeafCount
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T19:14:59.930622+00:00
-- url     : https://prove2.me/submissions/8cedd696-9f2b-4434-866d-81e26945edb0

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/Branching.lean:L34-L58
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.Branching.pow_le_activeLeafCount. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching

-- ---- from OAI.Combinatorics.BinaryEdit.Branching ----
namespace OAI

/-!
# Counting active leaves in a full ordered tree

A node is its path, a list of child labels. `activeLeafCount A v h`
counts the active descendants exactly `h` edges below `v`. The condition
`BranchesAtLeast A k v h` concerns only internal nodes of that finite
subtree; it makes no assertion about children below its leaves.
-/

namespace TreeEdit.BinaryLower.Branching

variable {α : Type*} [Fintype α]

/-- If every active internal node has at least `k` active children,
then an active root has at least `k ^ h` active leaves at depth `h`.
No branching condition is imposed below depth `h`. -/
theorem pow_le_activeLeafCount (A : List α → Prop) (k h : ℕ)
    (v : List α) (hbranch : BranchesAtLeast A k v h) (hv : A v) :
    k ^ h ≤ activeLeafCount A v h := by
  classical
  induction h generalizing v with
  | zero => simp [activeLeafCount, hv]
  | succ h ih =>
    rcases hbranch with ⟨hroot, hchildren⟩
    let S : Finset α := Finset.univ.filter fun i => A (v ++ [i])
    have hcard : k ≤ S.card := hroot hv
    have hchild : ∀ i ∈ S, k ^ h ≤ activeLeafCount A (v ++ [i]) h := by
      intro i hi
      exact ih (v ++ [i]) (hchildren i) (Finset.mem_filter.mp hi).2
    calc
      k ^ (h + 1) = k ^ h * k := pow_succ k h
      _ ≤ k ^ h * S.card := Nat.mul_le_mul_left _ hcard
      _ = ∑ _i ∈ S, k ^ h := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ S, activeLeafCount A (v ++ [i]) h :=
        Finset.sum_le_sum hchild
      _ ≤ ∑ i : α, activeLeafCount A (v ++ [i]) h :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = activeLeafCount A v (h + 1) := rfl

end TreeEdit.BinaryLower.Branching

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Branching


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.Branching.pow_le_activeLeafCount := @_root_.OAI.TreeEdit.BinaryLower.Branching.pow_le_activeLeafCount
