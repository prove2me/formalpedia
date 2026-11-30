-- Prove2me | solution 1 for MatchingLogic.witnessCollapseTheory_not_freshWitnessed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:29:23.791127+00:00
-- url     : https://prove2.me/submissions/b0b1b138-026a-420f-9d17-f3140f8f289b

module
public import Definitions.hex_a5.hex_5a.Def_LeanPool_MatchingLogic_EntryIII_Witnessed
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Definitions.hex_28.hex_d7.Def_LeanPool_MatchingLogic_EntryIII_WitnessedCollapse
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_16.hex_9f.Thm_MatchingLogic_Model_denote_captureAvoidingSubst
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_cb.hex_38.Thm_MatchingLogic_Pattern_IsCaptureAvoidingSubst_denote
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
public import Theorems.hex_de.hex_e0.Thm_MatchingLogic_denote_ex
public import Theorems.hex_63.hex_55.Thm_MatchingLogic_denote_imp
public import Theorems.hex_f9.hex_9f.Thm_MatchingLogic_denote_var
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
attribute [local simp] MatchingLogic.boxes_cons
attribute [local simp] MatchingLogic.boxes_nil
attribute [local simp] MatchingLogic.denote_app
attribute [local simp] MatchingLogic.denote_bot
attribute [local simp] MatchingLogic.denote_ex
attribute [local simp] MatchingLogic.denote_imp
attribute [local simp] MatchingLogic.denote_var



set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
open Set
noncomputable section
variable {S : Signature}
namespace MatchingLogic
theorem _root_.solution :
    ¬ FreshWitnessed witnessCollapseTheory := by
  intro hFresh
  let e : Pattern WitnessCollapseSig Nat := .ex 0 (.var 0)
  have he : e ∈ witnessCollapseTheory := by
    change true ∈ witnessCollapseModel.denote witnessCollapseRho e
    simp [e]
  obtain ⟨y, hyFresh, hyImp⟩ := hFresh he
  have hyNe : y ≠ 0 := by
    simpa [Pattern.allVars] using hyFresh
  change true ∈ witnessCollapseModel.denote witnessCollapseRho
    (.imp e (Pattern.captureAvoidingSubst 0 y (.var 0))) at hyImp
  have hePoint : true ∈ witnessCollapseModel.denote witnessCollapseRho e := he
  have hinstance :
      true ∉ witnessCollapseModel.denote witnessCollapseRho
        (Pattern.captureAvoidingSubst 0 y (.var 0)) := by
    rw [witnessCollapseModel.denote_captureAvoidingSubst]
    simp [witnessCollapseRho, hyNe]
  simp only [denote_imp, Set.mem_union, Set.mem_compl_iff] at hyImp
  exact hyImp.elim (fun hnot => hnot hePoint) (fun hmem => hinstance hmem)
end MatchingLogic
