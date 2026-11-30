-- Prove2me | solution 1 for DeciSigma1.Semantics.le_iff_forall_hasLabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:16:54.935879+00:00
-- url     : https://prove2.me/submissions/f955b910-0968-4cb7-9219-ef2c7a006d35

module
public import Definitions.hex_f3.hex_7a.Def_LeanPool_DeciSigma1_Semantics_Tree
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_d5.hex_16.Def_LeanPool_DeciSigma1_Semantics_Order
public import Theorems.hex_17.hex_55.Thm_DeciSigma1_Semantics_normalize_fn
public import Theorems.hex_29.hex_b9.Thm_DeciSigma1_Semantics_normalize_involutive
public import Theorems.hex_94.hex_f8.Thm_DeciSigma1_Semantics_normalize_bot
public import Theorems.hex_f3.hex_57.Thm_DeciSigma1_Semantics_normalize_top
public import Theorems.hex_f1.hex_b0.Thm_DeciSigma1_Semantics_normalize_node
public import Theorems.hex_51.hex_9a.Thm_DeciSigma1_Semantics_normalize_false_variance
public import Theorems.hex_10.hex_2a.Thm_DeciSigma1_Semantics_dual_fn
public import Theorems.hex_12.hex_b7.Thm_DeciSigma1_Semantics_dual_involutive
public import Theorems.hex_b3.hex_b9.Thm_DeciSigma1_Semantics_dual_bot
public import Theorems.hex_58.hex_36.Thm_DeciSigma1_Semantics_dual_top
public import Theorems.hex_fb.hex_0d.Thm_DeciSigma1_Semantics_dual_node
public import Theorems.hex_0b.hex_33.Thm_DeciSigma1_Semantics_normalize_true
public import Theorems.hex_c1.hex_a6.Thm_DeciSigma1_Semantics_dual_le_iff
public import Theorems.hex_e1.hex_87.Thm_DeciSigma1_Semantics_FTree_toTree_normalize
public import Theorems.hex_e7.hex_39.Thm_DeciSigma1_Semantics_FTree_toTree_dual
public import Theorems.hex_8b.hex_0b.Thm_DeciSigma1_Semantics_Tree_descend_bot
public import Theorems.hex_9d.hex_14.Thm_DeciSigma1_Semantics_Tree_descend_top
public import Theorems.hex_5c.hex_fe.Thm_DeciSigma1_Semantics_Tree_descend_node
public import Theorems.hex_76.hex_87.Thm_DeciSigma1_Semantics_Tree_trace_nil
public import Theorems.hex_c4.hex_db.Thm_DeciSigma1_Semantics_Tree_trace_cons
public import Theorems.hex_44.hex_53.Thm_DeciSigma1_Semantics_Tree_trace_bot
public import Theorems.hex_ca.hex_16.Thm_DeciSigma1_Semantics_Tree_trace_top
public import Theorems.hex_21.hex_94.Thm_DeciSigma1_Semantics_Tree_hasLabel_nil
public import Theorems.hex_ad.hex_0b.Thm_DeciSigma1_Semantics_Tree_hasLabel_bot
public import Theorems.hex_59.hex_19.Thm_DeciSigma1_Semantics_Tree_hasLabel_top
public import Theorems.hex_f0.hex_3e.Thm_DeciSigma1_Semantics_Tree_trace_eq_bot_iff
public import Theorems.hex_9a.hex_48.Thm_DeciSigma1_Semantics_Tree_trace_eq_top_iff
public import Theorems.hex_27.hex_ab.Thm_DeciSigma1_Semantics_Tree_not_le_iff_unsafe
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
public import Theorems.hex_48.hex_0d.Thm_DeciSigma1_Semantics_Tree_bot_le
public import Theorems.hex_14.hex_77.Thm_DeciSigma1_Semantics_Tree_le_bot_iff
public import Theorems.hex_3c.hex_e8.Thm_DeciSigma1_Semantics_Tree_le_top
public import Theorems.hex_2b.hex_27.Thm_DeciSigma1_Semantics_Tree_node_le_node_iff
public import Theorems.hex_65.hex_ea.Thm_DeciSigma1_Semantics_Tree_top_le_iff
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
attribute [local simp] DeciSigma1.Semantics.Tree.bot_le
attribute [local simp] DeciSigma1.Semantics.Tree.le_bot_iff
attribute [local simp] DeciSigma1.Semantics.Tree.le_top
attribute [local simp] DeciSigma1.Semantics.Tree.node_le_node_iff
attribute [local simp] DeciSigma1.Semantics.Tree.top_le_iff


attribute [local simp] DeciSigma1.Semantics.normalize_fn
attribute [local simp] DeciSigma1.Semantics.normalize_involutive
attribute [local simp] DeciSigma1.Semantics.normalize_bot
attribute [local simp] DeciSigma1.Semantics.normalize_top
attribute [local simp] DeciSigma1.Semantics.normalize_node
attribute [local simp] DeciSigma1.Semantics.normalize_false_variance
attribute [local simp] DeciSigma1.Semantics.dual_fn
attribute [local simp] DeciSigma1.Semantics.dual_involutive
attribute [local simp] DeciSigma1.Semantics.dual_bot
attribute [local simp] DeciSigma1.Semantics.dual_top
attribute [local simp] DeciSigma1.Semantics.dual_node
attribute [local simp] DeciSigma1.Semantics.normalize_true
attribute [local simp] DeciSigma1.Semantics.dual_le_iff
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_normalize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_dual
attribute [local simp] DeciSigma1.Semantics.Tree.descend_bot
attribute [local simp] DeciSigma1.Semantics.Tree.descend_top
attribute [local simp] DeciSigma1.Semantics.Tree.descend_node
attribute [local simp] DeciSigma1.Semantics.Tree.trace_nil
attribute [local simp] DeciSigma1.Semantics.Tree.trace_cons
attribute [local simp] DeciSigma1.Semantics.Tree.trace_bot
attribute [local simp] DeciSigma1.Semantics.Tree.trace_top
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_nil
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_bot
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_top

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
variable {n : ℕ}
namespace DeciSigma1.Semantics
theorem _root_.solution (t u : Tree n) :
    t ≤ u ↔ ∀ π, (t.HasLabel π .top → u.HasLabel π .top) ∧
      (u.HasLabel π .bot → t.HasLabel π .bot) := by
  have h := Tree.not_le_iff_unsafe t u
  simp only [ne_eq, Tree.trace_eq_bot_iff, Tree.trace_eq_top_iff] at h
  classical
  constructor
  · intro hle π
    constructor
    · intro ht
      by_contra hu
      exact (h.mpr ⟨π, Or.inr ⟨ht, hu⟩⟩) hle
    · intro hu
      by_contra ht
      exact (h.mpr ⟨π, Or.inl ⟨ht, hu⟩⟩) hle
  · intro hs
    by_contra hn
    obtain ⟨π, ⟨ht, hu⟩ | ⟨ht, hu⟩⟩ := h.mp hn
    · exact ht ((hs π).2 hu)
    · exact hu ((hs π).1 ht)
end DeciSigma1.Semantics
