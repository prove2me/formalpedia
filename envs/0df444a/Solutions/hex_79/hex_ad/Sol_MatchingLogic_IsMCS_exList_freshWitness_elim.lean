-- Prove2me | solution 1 for MatchingLogic.IsMCS.exList_freshWitness_elim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:30:44.568858+00:00
-- url     : https://prove2.me/submissions/c0e9ea8e-116c-44dd-aa84-059ae05bd205

module
public import Definitions.hex_f0.hex_4f.Def_LeanPool_MatchingLogic_EntryIII_WitnessPush
public import Definitions.hex_a5.hex_5a.Def_LeanPool_MatchingLogic_EntryIII_Witnessed
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_ff.hex_7d.Def_LeanPool_MatchingLogic_EntryIII_FreshWitnessElim
public import Theorems.hex_0c.hex_17.Thm_MatchingLogic_IsMCS_freshWitness_elim
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_b6.hex_82.Thm_MatchingLogic_LocProvable_mp
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_58.hex_c8.Thm_MatchingLogic_Pattern_captureAvoidingSubst_eq_substVar_of_fresh
public import Theorems.hex_e0.hex_5d.Thm_MatchingLogic_Pattern_substVar_exList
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
variable {S : Signature}
namespace MatchingLogic
namespace IsMCS
theorem _root_.solution {Gamma : Set (Pattern S Nat)}
    (hM : IsMCS Gamma) (hW : FreshWitnessed Gamma)
    (ys : List Nat) (hys : ys.Nodup) (p : Pattern S Nat)
    (hmem : Pattern.exList ys p ∈ Gamma) :
    ∃ zs, Pattern.FreshExListTrace ys zs p ∧ Pattern.substList ys zs p ∈ Gamma := by
  induction ys generalizing p with
  | nil =>
      exact ⟨[], trivial, by simpa [Pattern.exList, Pattern.substList] using hmem⟩
  | cons y ys ih =>
      rcases List.nodup_cons.mp hys with ⟨hyNotMem, hysNodup⟩
      have hynot : ∀ a ∈ ys, y ≠ a := by
        intro a ha hEq
        exact hyNotMem (by simpa [hEq] using ha)
      have htailmem : Pattern.ex y (Pattern.exList ys p) ∈ Gamma := by
        simpa [Pattern.exList] using hmem
      obtain ⟨z, hzfresh, hsub⟩ := hM.freshWitness_elim hW htailmem
      have hraw : substVar y z (Pattern.exList ys p) ∈ Gamma := by
        simpa [Pattern.captureAvoidingSubst_eq_substVar_of_fresh hzfresh] using hsub
      have hnext : Pattern.exList ys (substVar y z p) ∈ Gamma := by
        rw [← Pattern.substVar_exList ys p hynot]
        exact hraw
      obtain ⟨zs, htrace, hlast⟩ := ih hysNodup (substVar y z p) hnext
      refine ⟨z :: zs, ?_, ?_⟩
      · exact ⟨hzfresh, htrace⟩
      · simpa [Pattern.substList] using hlast
end IsMCS
end MatchingLogic
