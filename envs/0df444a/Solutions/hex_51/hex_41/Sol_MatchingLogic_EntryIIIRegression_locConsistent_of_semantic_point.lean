-- Prove2me | solution 1 for MatchingLogic.EntryIIIRegression.locConsistent_of_semantic_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:40:56.996259+00:00
-- url     : https://prove2.me/submissions/3e2c8115-c8f8-4560-a5b7-5ce35d4b1a59

module
public import Definitions.hex_64.hex_31.Def_LeanPool_MatchingLogic_EntryIII_Completion
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Mathlib.Logic.Equiv.List
public import Definitions.hex_95.hex_f4.Def_LeanPool_MatchingLogic_EntryIII_CanonicalConstruction
public import Definitions.hex_b1.hex_ab.Def_LeanPool_MatchingLogic_EntryIII_Conclusion
public import Definitions.hex_6c.hex_d6.Def_LeanPool_MatchingLogic_EntryIII_SignatureRestriction
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.Nat
public import Definitions.hex_f4.hex_ca.Def_LeanPool_MatchingLogic_EntryIII_Regression
public import Theorems.hex_e9.hex_7f.Thm_MatchingLogic_AppCtx_plug_comp
public import Theorems.hex_78.hex_a9.Thm_MatchingLogic_CanonicalCarrier_coe_mk
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_cb.hex_3f.Thm_MatchingLogic_Model_denote_conj_eq_denoteSet_list
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_cb.hex_38.Thm_MatchingLogic_Pattern_IsCaptureAvoidingSubst_denote
public import Theorems.hex_aa.hex_7b.Thm_MatchingLogic_Pattern_rename_comp
public import Theorems.hex_90.hex_cd.Thm_MatchingLogic_Pattern_rename_id
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_3b.hex_11.Thm_MatchingLogic_canonicalModel_interp
public import Theorems.hex_61.hex_43.Thm_MatchingLogic_canonicalStep_iff
public import Theorems.hex_ff.hex_da.Thm_MatchingLogic_completedModel_interp
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
public import Theorems.hex_de.hex_e0.Thm_MatchingLogic_denote_ex
public import Theorems.hex_63.hex_55.Thm_MatchingLogic_denote_imp
public import Theorems.hex_f9.hex_9f.Thm_MatchingLogic_denote_var
public import Theorems.hex_93.hex_d9.Thm_MatchingLogic_generatedModel_interp
public import Theorems.hex_b4.hex_fa.Thm_MatchingLogic_generatingContext_nil
public import Theorems.hex_66.hex_18.Thm_MatchingLogic_generatingStepContext_plug
public import Theorems.hex_1c.hex_42.Thm_MatchingLogic_mem_canonicalInterp
public import Theorems.hex_ba.hex_0d.Thm_MatchingLogic_mem_completedInterp
public import Theorems.hex_a8.hex_81.Thm_MatchingLogic_mem_generatedInterp
public import Theorems.hex_13.hex_9f.Thm_MatchingLogic_soundness
attribute [local simp] MatchingLogic.AppCtx.plug_comp
attribute [local simp] MatchingLogic.CanonicalCarrier.coe_mk
attribute [local simp] MatchingLogic.FV_app
attribute [local simp] MatchingLogic.FV_bot
attribute [local simp] MatchingLogic.FV_box
attribute [local simp] MatchingLogic.FV_boxes
attribute [local simp] MatchingLogic.FV_dia
attribute [local simp] MatchingLogic.FV_ex
attribute [local simp] MatchingLogic.FV_imp
attribute [local simp] MatchingLogic.FV_var
attribute [local simp] MatchingLogic.Model.reachWord_cons
attribute [local simp] MatchingLogic.Model.reachWord_nil
attribute [local simp] MatchingLogic.Pattern.rename_comp
attribute [local simp] MatchingLogic.Pattern.rename_id
attribute [local simp] MatchingLogic.boxes_cons
attribute [local simp] MatchingLogic.boxes_nil
attribute [local simp] MatchingLogic.canonicalModel_interp
attribute [local simp] MatchingLogic.canonicalStep_iff
attribute [local simp] MatchingLogic.completedModel_interp
attribute [local simp] MatchingLogic.denote_app
attribute [local simp] MatchingLogic.denote_bot
attribute [local simp] MatchingLogic.denote_ex
attribute [local simp] MatchingLogic.denote_imp
attribute [local simp] MatchingLogic.denote_var
attribute [local simp] MatchingLogic.generatedModel_interp
attribute [local simp] MatchingLogic.generatingContext_nil
attribute [local simp] MatchingLogic.generatingStepContext_plug
attribute [local simp] MatchingLogic.mem_canonicalInterp
attribute [local simp] MatchingLogic.mem_completedInterp
attribute [local simp] MatchingLogic.mem_generatedInterp



set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set
namespace MatchingLogic.EntryIIIRegression
theorem _root_.solution
    {Gamma : Set (Pattern AuditSig Nat)}
    (M : Model AuditSig) (rho : Nat → M.carrier) (u : M.carrier)
    (hu : u ∈ M.denoteSet rho Gamma) :
    LocConsistent Gamma := by
  intro hbot
  rcases hbot with ⟨l, hl, hp⟩
  have hglobal : GlobalCons (∅ : Set (Pattern AuditSig Nat))
      (.imp (conj l) .bot) := soundness _ _ hp
  have htotal := hglobal M (by simp [Model.SatSet]) rho
  have huList : u ∈ M.denoteSet rho {delta | delta ∈ l} := by
    simp only [Model.denoteSet, Set.mem_iInter] at hu ⊢
    intro delta hdelta
    exact hu delta (hl delta hdelta)
  have huConj : u ∈ M.denote rho (conj l) := by
    rw [M.denote_conj_eq_denoteSet_list]
    exact huList
  have huImp : u ∈ M.denote rho (.imp (conj l) .bot) := by
    rw [htotal]
    simp
  simp only [denote_imp, denote_bot, Set.union_empty, Set.mem_compl_iff] at huImp
  exact huImp huConj
end MatchingLogic.EntryIIIRegression
