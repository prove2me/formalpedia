-- Prove2me | solution 1 for DeciSigma1.Full.Closure.sat_iff_isSolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:43:37.268486+00:00
-- url     : https://prove2.me/submissions/30b8dbc2-0f6f-45d2-acc3-e588865c64e6

module
public import Definitions.hex_54.hex_76.Def_LeanPool_DeciSigma1_Full_Models_Observations
public import Definitions.hex_6e.hex_98.Def_LeanPool_DeciSigma1_Full_Closure_Basic
public import Theorems.hex_5c.hex_6a.Thm_DeciSigma1_Full_Closure_leaf_extension
public import Theorems.hex_21.hex_94.Thm_DeciSigma1_Full_Closure_treeLe_iff_leaf
public import Theorems.hex_3a.hex_3c.Thm_DeciSigma1_Full_Closure_configSet_consistent
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_ea.hex_55.Thm_DeciSigma1_Constraints_holdsT_map
public import Theorems.hex_64.hex_2b.Thm_DeciSigma1_Constraints_holds_false
public import Theorems.hex_91.hex_54.Thm_DeciSigma1_Constraints_sat_false
public import Theorems.hex_f1.hex_a0.Thm_DeciSigma1_Full_Models_GroundBound_holds_map
public import Theorems.hex_1a.hex_e7.Thm_DeciSigma1_Full_Models_PrefixPair_nonBottomPrefixes_realize
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_e7.hex_39.Thm_DeciSigma1_Semantics_FTree_toTree_dual
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_e1.hex_87.Thm_DeciSigma1_Semantics_FTree_toTree_normalize
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
public import Theorems.hex_48.hex_0d.Thm_DeciSigma1_Semantics_Tree_bot_le
public import Theorems.hex_8b.hex_0b.Thm_DeciSigma1_Semantics_Tree_descend_bot
public import Theorems.hex_5c.hex_fe.Thm_DeciSigma1_Semantics_Tree_descend_node
public import Theorems.hex_9d.hex_14.Thm_DeciSigma1_Semantics_Tree_descend_top
public import Theorems.hex_ad.hex_0b.Thm_DeciSigma1_Semantics_Tree_hasLabel_bot
public import Theorems.hex_21.hex_94.Thm_DeciSigma1_Semantics_Tree_hasLabel_nil
public import Theorems.hex_59.hex_19.Thm_DeciSigma1_Semantics_Tree_hasLabel_top
public import Theorems.hex_14.hex_77.Thm_DeciSigma1_Semantics_Tree_le_bot_iff
public import Theorems.hex_3c.hex_e8.Thm_DeciSigma1_Semantics_Tree_le_top
public import Theorems.hex_2b.hex_27.Thm_DeciSigma1_Semantics_Tree_node_le_node_iff
public import Theorems.hex_65.hex_ea.Thm_DeciSigma1_Semantics_Tree_top_le_iff
public import Theorems.hex_44.hex_53.Thm_DeciSigma1_Semantics_Tree_trace_bot
public import Theorems.hex_c4.hex_db.Thm_DeciSigma1_Semantics_Tree_trace_cons
public import Theorems.hex_76.hex_87.Thm_DeciSigma1_Semantics_Tree_trace_nil
public import Theorems.hex_ca.hex_16.Thm_DeciSigma1_Semantics_Tree_trace_top
public import Theorems.hex_29.hex_61.Thm_DeciSigma1_Semantics_bot_treeLe
public import Theorems.hex_b3.hex_b9.Thm_DeciSigma1_Semantics_dual_bot
public import Theorems.hex_10.hex_2a.Thm_DeciSigma1_Semantics_dual_fn
public import Theorems.hex_12.hex_b7.Thm_DeciSigma1_Semantics_dual_involutive
public import Theorems.hex_c1.hex_a6.Thm_DeciSigma1_Semantics_dual_le_iff
public import Theorems.hex_fb.hex_0d.Thm_DeciSigma1_Semantics_dual_node
public import Theorems.hex_58.hex_36.Thm_DeciSigma1_Semantics_dual_top
public import Theorems.hex_74.hex_29.Thm_DeciSigma1_Semantics_node_treeLe_node_iff
public import Theorems.hex_94.hex_f8.Thm_DeciSigma1_Semantics_normalize_bot
public import Theorems.hex_51.hex_9a.Thm_DeciSigma1_Semantics_normalize_false_variance
public import Theorems.hex_17.hex_55.Thm_DeciSigma1_Semantics_normalize_fn
public import Theorems.hex_29.hex_b9.Thm_DeciSigma1_Semantics_normalize_involutive
public import Theorems.hex_f1.hex_b0.Thm_DeciSigma1_Semantics_normalize_node
public import Theorems.hex_f3.hex_57.Thm_DeciSigma1_Semantics_normalize_top
public import Theorems.hex_0b.hex_33.Thm_DeciSigma1_Semantics_normalize_true
public import Theorems.hex_5b.hex_00.Thm_DeciSigma1_Semantics_top_treeLe_iff
public import Theorems.hex_02.hex_73.Thm_DeciSigma1_Semantics_treeLe_bot_iff
public import Theorems.hex_c5.hex_02.Thm_DeciSigma1_Semantics_treeLe_false_iff_le
public import Theorems.hex_18.hex_5f.Thm_DeciSigma1_Semantics_treeLe_top
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Constraints.holdsT_map
attribute [local simp] DeciSigma1.Constraints.holds_false
attribute [local simp] DeciSigma1.Constraints.sat_false
attribute [local simp] DeciSigma1.Full.Models.GroundBound.holds_map
attribute [local simp] DeciSigma1.Full.Models.PrefixPair.nonBottomPrefixes_realize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_dual
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_normalize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
attribute [local simp] DeciSigma1.Semantics.Tree.bot_le
attribute [local simp] DeciSigma1.Semantics.Tree.descend_bot
attribute [local simp] DeciSigma1.Semantics.Tree.descend_node
attribute [local simp] DeciSigma1.Semantics.Tree.descend_top
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_bot
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_nil
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_top
attribute [local simp] DeciSigma1.Semantics.Tree.le_bot_iff
attribute [local simp] DeciSigma1.Semantics.Tree.le_top
attribute [local simp] DeciSigma1.Semantics.Tree.node_le_node_iff
attribute [local simp] DeciSigma1.Semantics.Tree.top_le_iff
attribute [local simp] DeciSigma1.Semantics.Tree.trace_bot
attribute [local simp] DeciSigma1.Semantics.Tree.trace_cons
attribute [local simp] DeciSigma1.Semantics.Tree.trace_nil
attribute [local simp] DeciSigma1.Semantics.Tree.trace_top
attribute [local simp] DeciSigma1.Semantics.bot_treeLe
attribute [local simp] DeciSigma1.Semantics.dual_bot
attribute [local simp] DeciSigma1.Semantics.dual_fn
attribute [local simp] DeciSigma1.Semantics.dual_involutive
attribute [local simp] DeciSigma1.Semantics.dual_le_iff
attribute [local simp] DeciSigma1.Semantics.dual_node
attribute [local simp] DeciSigma1.Semantics.dual_top
attribute [local simp] DeciSigma1.Semantics.node_treeLe_node_iff
attribute [local simp] DeciSigma1.Semantics.normalize_bot
attribute [local simp] DeciSigma1.Semantics.normalize_false_variance
attribute [local simp] DeciSigma1.Semantics.normalize_fn
attribute [local simp] DeciSigma1.Semantics.normalize_involutive
attribute [local simp] DeciSigma1.Semantics.normalize_node
attribute [local simp] DeciSigma1.Semantics.normalize_top
attribute [local simp] DeciSigma1.Semantics.normalize_true
attribute [local simp] DeciSigma1.Semantics.top_treeLe_iff
attribute [local simp] DeciSigma1.Semantics.treeLe_bot_iff
attribute [local simp] DeciSigma1.Semantics.treeLe_false_iff_le
attribute [local simp] DeciSigma1.Semantics.treeLe_top
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Full DeciSigma1.Full.Closure
open DeciSigma1.Semantics
open DeciSigma1.Constraints
variable {n : ℕ}
variable {V : Type*} {c : Fin n → Bool} {Γ : List (LitT n V)}
namespace DeciSigma1.Full.Closure
theorem _root_.solution (ρ : V → Semantics.Tree n) :
    SatT c ρ Γ ↔ IsSolution c Γ (configSet c ρ) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, configSet_consistent ρ⟩
    · intro p q hpq hp
      cases hpq with
      | extend v s w i => exact leaf_extension c (ρ v) s w [i] hp
      | move hm =>
        cases hm with
        | copyPlus hl => exact ((treeLe_iff_leaf _ _ _).mp (h _ hl)).1 hp
        | copyMinus hl => exact ((treeLe_iff_leaf _ _ _).mp (h _ hl)).2 hp
        | fLePush i hl =>
          apply ((treeLe_iff_leaf _ _ _).mp (h _ hl)).1
          simpa [configSet] using hp
        | fLePop i hl =>
          have hh := ((treeLe_iff_leaf _ _ _).mp (h _ hl)).2 hp
          simpa [configSet] using hh
        | leFPop i hl =>
          have hh := ((treeLe_iff_leaf _ _ _).mp (h _ hl)).1 hp
          simpa [configSet] using hh
        | leFPush i hl =>
          apply ((treeLe_iff_leaf _ _ _).mp (h _ hl)).2
          simpa [configSet] using hp
    · intro p hp
      cases hp with
      | bot hl => exact (leaf_root_minus c _).mpr (h _ hl)
      | top hl => exact (leaf_root_plus c _).mpr (h _ hl)
    · intro p hp hn
      cases hn with
      | fLe hl =>
          exact leaf_node_nil c _ true (((treeLe_iff_leaf _ _ _).mp (h _ hl)).2 hp)
      | leF hl =>
          exact leaf_node_nil c _ false (((treeLe_iff_leaf _ _ _).mp (h _ hl)).1 hp)
  · intro h l hl
    cases l with
    | le u v =>
      exact (treeLe_iff_leaf _ _ _).mpr
        ⟨fun _ hw => h.closed (.move (.copyPlus hl)) hw,
         fun _ hw => h.closed (.move (.copyMinus hl)) hw⟩
    | fLe a u =>
      apply (treeLe_iff_leaf _ _ _).mpr
      constructor
      · intro w hw
        cases w with
        | nil => exact (leaf_node_nil c _ false hw).elim
        | cons i w =>
          apply h.closed (.move (.fLePush i hl))
          simpa [configSet] using hw
      · intro w hw
        cases w with
        | nil => exact (h.avoids hw (.fLe hl)).elim
        | cons i w =>
          have hh := h.closed (.move (.fLePop i hl)) hw
          simpa [configSet] using hh
    | leF u a =>
      apply (treeLe_iff_leaf _ _ _).mpr
      constructor
      · intro w hw
        cases w with
        | nil => exact (h.avoids hw (.leF hl)).elim
        | cons i w =>
          have hh := h.closed (.move (.leFPop i hl)) hw
          simpa [configSet] using hh
      · intro w hw
        cases w with
        | nil => exact (leaf_node_nil c _ true hw).elim
        | cons i w =>
          apply h.closed (.move (.leFPush i hl))
          simpa [configSet] using hw
    | eqBot u => exact (leaf_root_minus c _).mp (h.facts (.bot hl))
    | eqTop u => exact (leaf_root_plus c _).mp (h.facts (.top hl))
end DeciSigma1.Full.Closure
