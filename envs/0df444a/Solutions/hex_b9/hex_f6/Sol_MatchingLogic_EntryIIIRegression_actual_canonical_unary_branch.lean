-- Prove2me | solution 1 for MatchingLogic.EntryIIIRegression.actual_canonical_unary_branch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:46:03.574866+00:00
-- url     : https://prove2.me/submissions/d44c5c72-6a5e-4518-975f-d38167dcf853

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
public import Theorems.hex_4c.hex_aa.Thm_MatchingLogic_EntryIIIRegression_unary_singleton_locConsistent
public import Theorems.hex_ca.hex_25.Thm_MatchingLogic_EntryIIIRegression_canonical_existence_unary_branch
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
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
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
public import Theorems.hex_84.hex_4f.Thm_MatchingLogic_finite_locConsistent_extend_freshWitnessed_isMCS
public import Theorems.hex_93.hex_d9.Thm_MatchingLogic_generatedModel_interp
public import Theorems.hex_b4.hex_fa.Thm_MatchingLogic_generatingContext_nil
public import Theorems.hex_66.hex_18.Thm_MatchingLogic_generatingStepContext_plug
public import Theorems.hex_1c.hex_42.Thm_MatchingLogic_mem_canonicalInterp
public import Theorems.hex_ba.hex_0d.Thm_MatchingLogic_mem_completedInterp
public import Theorems.hex_a8.hex_81.Thm_MatchingLogic_mem_generatedInterp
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
attribute [local instance] MatchingLogic.EntryIIIRegression.instEncodableAuditSym
attribute [local instance] MatchingLogic.EntryIIIRegression.auditPatternCountable
namespace MatchingLogic.EntryIIIRegression
theorem _root_.solution :
    ∃ root : CanonicalCarrier AuditSig,
      ∃ components : Fin (AuditSig.arity AuditSym.unary) →
          CanonicalCarrier AuditSig,
        (Pattern.var 0 : Pattern AuditSig Nat) ∈
            (components ⟨0, by simp⟩).val ∧
          root ∈ canonicalInterp AuditSym.unary components := by
  have hconsistent : LocConsistent
      {delta : Pattern AuditSig Nat | delta ∈ [unaryPattern]} := by
    simpa using unary_singleton_locConsistent
  obtain ⟨Delta, hbase, hM, hW⟩ :=
    finite_locConsistent_extend_freshWitnessed_isMCS
      [unaryPattern] hconsistent
  let root : CanonicalCarrier AuditSig := ⟨Delta, hM, hW⟩
  have happ : unaryPattern ∈ root.val := hbase (by simp)
  obtain ⟨components, hargs, hinterp⟩ :=
    canonical_existence_unary_branch root happ
  exact ⟨root, components, hargs ⟨0, by simp⟩, hinterp⟩
end MatchingLogic.EntryIIIRegression
