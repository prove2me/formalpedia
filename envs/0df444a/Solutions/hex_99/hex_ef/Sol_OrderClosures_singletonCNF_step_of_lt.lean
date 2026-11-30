-- Prove2me | solution 1 for OrderClosures.singletonCNF_step_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:08:57.094801+00:00
-- url     : https://prove2.me/submissions/435aab4d-82a9-49f9-ac20-949f11c7c532

module
public import Definitions.hex_c0.hex_dc.Def_LeanPool_OrderClosures_GaoLeungProblem_OrdinalSpace
public import Definitions.hex_11.hex_dd.Def_LeanPool_OrderClosures_GaoLeungProblem_StageFormula
public import Theorems.hex_72.hex_ea.Thm_ClosedOrderIdeal_inf_toSubmodule
public import Theorems.hex_36.hex_19.Thm_ClosedOrderIdeal_mem_sInf
public import Theorems.hex_03.hex_a1.Thm_ClosedOrderIdeal_sup_toSubmodule
public import Theorems.hex_de.hex_61.Thm_LLexpr_NormalForm_eval_add
public import Theorems.hex_ce.hex_97.Thm_LLexpr_NormalForm_eval_inf
public import Theorems.hex_78.hex_70.Thm_LLexpr_NormalForm_eval_negate
public import Theorems.hex_b1.hex_bb.Thm_LLexpr_NormalForm_eval_smul
public import Theorems.hex_0b.hex_e2.Thm_LLexpr_NormalForm_eval_sup
public import Theorems.hex_38.hex_72.Thm_LLexpr_NormalForm_eval_var
public import Theorems.hex_09.hex_62.Thm_LLexpr_NormalForm_eval_zero
public import Theorems.hex_cd.hex_ec.Thm_LLexpr_SupLinearCombination_eval_add
public import Theorems.hex_c3.hex_17.Thm_LLexpr_SupLinearCombination_eval_singleton
public import Theorems.hex_e5.hex_16.Thm_LLexpr_SupLinearCombination_eval_smul
public import Theorems.hex_fe.hex_3d.Thm_LLexpr_SupLinearCombination_eval_sup
public import Theorems.hex_79.hex_13.Thm_LLexpr_eval_add
public import Theorems.hex_92.hex_3d.Thm_LLexpr_eval_inf
public import Theorems.hex_fa.hex_7c.Thm_LLexpr_eval_reindexExpr
public import Theorems.hex_64.hex_40.Thm_LLexpr_eval_smul
public import Theorems.hex_55.hex_07.Thm_LLexpr_eval_sup
public import Theorems.hex_91.hex_66.Thm_LLexpr_eval_var
public import Theorems.hex_37.hex_d7.Thm_LLexpr_eval_zero
public import Theorems.hex_5f.hex_0f.Thm_LLexpr_normalize_eval
public import Theorems.hex_95.hex_53.Thm_OrderClosures_cnf_singleton_spec
public import Theorems.hex_d5.hex_1a.Thm_OrderConvergesTo_le
public import Theorems.hex_99.hex_c2.Thm_Positive_extension_apply
public import Theorems.hex_50.hex_88.Thm_VectorSublattice_coe_toSubmodule
public import Theorems.hex_3e.hex_e8.Thm_VectorSublattice_mem_bot
public import Theorems.hex_27.hex_28.Thm_VectorSublattice_mem_top
public import Theorems.hex_4e.hex_fd.Thm_coe_toCompletionVecLatHom
attribute [local simp] ClosedOrderIdeal.inf_toSubmodule
attribute [local simp] ClosedOrderIdeal.mem_sInf
attribute [local simp] ClosedOrderIdeal.sup_toSubmodule
attribute [local simp] LLexpr.NormalForm.eval_add
attribute [local simp] LLexpr.NormalForm.eval_inf
attribute [local simp] LLexpr.NormalForm.eval_negate
attribute [local simp] LLexpr.NormalForm.eval_smul
attribute [local simp] LLexpr.NormalForm.eval_sup
attribute [local simp] LLexpr.NormalForm.eval_var
attribute [local simp] LLexpr.NormalForm.eval_zero
attribute [local simp] LLexpr.SupLinearCombination.eval_add
attribute [local simp] LLexpr.SupLinearCombination.eval_singleton
attribute [local simp] LLexpr.SupLinearCombination.eval_smul
attribute [local simp] LLexpr.SupLinearCombination.eval_sup
attribute [local simp] LLexpr.eval_add
attribute [local simp] LLexpr.eval_inf
attribute [local simp] LLexpr.eval_reindexExpr
attribute [local simp] LLexpr.eval_smul
attribute [local simp] LLexpr.eval_sup
attribute [local simp] LLexpr.eval_var
attribute [local simp] LLexpr.eval_zero
attribute [local simp] LLexpr.normalize_eval
attribute [local simp] Positive.extension_apply
attribute [local simp] VectorSublattice.coe_toSubmodule
attribute [local simp] VectorSublattice.mem_bot
attribute [local simp] VectorSublattice.mem_top
attribute [local simp] coe_toCompletionVecLatHom



set_option autoImplicit true
@[expose] public section
public section
open OrderClosures
open Set
universe u v
namespace OrderClosures
theorem _root_.solution
    {q r δ d ε e : Ordinal.{u}}
    (hq : Ordinal.CNF Ordinal.omega0 q = [(δ, d)])
    (hr : Ordinal.CNF Ordinal.omega0 r = [(ε, e)]) (hqr : q < r) :
    (ε = δ ∧ d < e) ∨ δ < ε := by
  obtain ⟨hqeq, _, _, hlogq⟩ := cnf_singleton_spec hq
  obtain ⟨hreq, _, _, hlogr⟩ := cnf_singleton_spec hr
  have hδε : δ ≤ ε := by
    have := Ordinal.log_mono_right Ordinal.omega0 hqr.le
    simpa only [hlogq, hlogr] using this
  rcases hδε.eq_or_lt with hδε | hδε
  · left
    refine ⟨hδε.symm, ?_⟩
    rw [← hδε] at hreq
    by_contra h
    have hed : e ≤ d := le_of_not_gt h
    have hmul : Ordinal.omega0 ^ δ * e ≤ Ordinal.omega0 ^ δ * d :=
      mul_le_mul_right hed _
    exact (not_le_of_gt (by rw [← hqeq, ← hreq]; exact hqr)) hmul
  · exact Or.inr hδε
end OrderClosures
