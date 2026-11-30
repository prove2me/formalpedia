-- Prove2me | solution 1 for DeciSigma1.Semantics.isRegular_sUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:16:38.761433+00:00
-- url     : https://prove2.me/submissions/b8d7be32-5fc7-4174-87c4-9b1f87abce07

module
public import Definitions.hex_2e.hex_93.Def_LeanPool_DeciSigma1_Automata_Basic
public import Definitions.hex_f3.hex_7a.Def_LeanPool_DeciSigma1_Semantics_Tree
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Finite.Prod
public import Definitions.hex_45.hex_df.Def_LeanPool_DeciSigma1_Semantics_Classes
public import Theorems.hex_40.hex_95.Thm_DeciSigma1_Semantics_isRegular_union
public import Theorems.hex_30.hex_90.Thm_DeciSigma1_Semantics_isRegular_empty
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
public import Theorems.hex_48.hex_0d.Thm_DeciSigma1_Semantics_Tree_bot_le
public import Theorems.hex_14.hex_77.Thm_DeciSigma1_Semantics_Tree_le_bot_iff
public import Theorems.hex_3c.hex_e8.Thm_DeciSigma1_Semantics_Tree_le_top
public import Theorems.hex_2b.hex_27.Thm_DeciSigma1_Semantics_Tree_node_le_node_iff
public import Theorems.hex_65.hex_ea.Thm_DeciSigma1_Semantics_Tree_top_le_iff
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
attribute [local simp] DeciSigma1.Semantics.Tree.bot_le
attribute [local simp] DeciSigma1.Semantics.Tree.le_bot_iff
attribute [local simp] DeciSigma1.Semantics.Tree.le_top
attribute [local simp] DeciSigma1.Semantics.Tree.node_le_node_iff
attribute [local simp] DeciSigma1.Semantics.Tree.top_le_iff
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
open DeciSigma1.Automata
variable {n : ℕ}
namespace DeciSigma1.Semantics
theorem _root_.solution {F : Set (Language n)} (hf : F.Finite) (h : ∀ L ∈ F, IsRegular L) :
    IsRegular (⋃₀ F) := by
  induction F, hf using Set.Finite.induction_on with
  | empty => simpa using (isRegular_empty (n := n))
  | @insert L F hn hf ih =>
    rw [Set.sUnion_insert]
    exact isRegular_union (h L (by simp)) (ih (fun A hA => h A (by simp [hA])))
end DeciSigma1.Semantics
