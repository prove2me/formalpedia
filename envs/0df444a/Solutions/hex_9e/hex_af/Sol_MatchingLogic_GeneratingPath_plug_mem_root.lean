-- Prove2me | solution 1 for MatchingLogic.GeneratingPath.plug_mem_root
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:32:02.747897+00:00
-- url     : https://prove2.me/submissions/8978a6b7-00c1-4abc-a38f-1b3d01d9a467

module
public import Definitions.hex_d0.hex_6b.Def_LeanPool_MatchingLogic_EntryIII_CanonicalCore
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_df.hex_ae.Def_LeanPool_MatchingLogic_EntryIII_Generated
public import Theorems.hex_e9.hex_7f.Thm_MatchingLogic_AppCtx_plug_comp
public import Theorems.hex_61.hex_43.Thm_MatchingLogic_canonicalStep_iff
public import Theorems.hex_a8.hex_81.Thm_MatchingLogic_mem_generatedInterp
public import Theorems.hex_93.hex_d9.Thm_MatchingLogic_generatedModel_interp
public import Theorems.hex_66.hex_18.Thm_MatchingLogic_generatingStepContext_plug
public import Theorems.hex_b4.hex_fa.Thm_MatchingLogic_generatingContext_nil
public import Theorems.hex_1b.hex_da.Thm_MatchingLogic_generatingContext_append
public import Theorems.hex_c2.hex_4a.Thm_MatchingLogic_CanonicalCarrier_top_mem
public import Theorems.hex_78.hex_a9.Thm_MatchingLogic_CanonicalCarrier_coe_mk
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
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_3b.hex_11.Thm_MatchingLogic_canonicalModel_interp
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
public import Theorems.hex_de.hex_e0.Thm_MatchingLogic_denote_ex
public import Theorems.hex_63.hex_55.Thm_MatchingLogic_denote_imp
public import Theorems.hex_f9.hex_9f.Thm_MatchingLogic_denote_var
public import Theorems.hex_1c.hex_42.Thm_MatchingLogic_mem_canonicalInterp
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
attribute [local simp] MatchingLogic.boxes_cons
attribute [local simp] MatchingLogic.boxes_nil
attribute [local simp] MatchingLogic.canonicalModel_interp
attribute [local simp] MatchingLogic.denote_app
attribute [local simp] MatchingLogic.denote_bot
attribute [local simp] MatchingLogic.denote_ex
attribute [local simp] MatchingLogic.denote_imp
attribute [local simp] MatchingLogic.denote_var
attribute [local simp] MatchingLogic.mem_canonicalInterp


attribute [local simp] MatchingLogic.AppCtx.plug_comp
attribute [local simp] MatchingLogic.canonicalStep_iff
attribute [local simp] MatchingLogic.mem_generatedInterp
attribute [local simp] MatchingLogic.generatedModel_interp
attribute [local simp] MatchingLogic.generatingStepContext_plug
attribute [local simp] MatchingLogic.generatingContext_nil

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
open Set
variable {S : Signature}
noncomputable section
attribute [local instance] MatchingLogic.instDecidableEqPatternNatGenerated
namespace MatchingLogic
namespace GeneratingPath
theorem _root_.solution {root world : CanonicalCarrier S}
    {path : List (Coord S)} (hpath : GeneratingPath root world path)
    {p : Pattern S Nat} (hp : p ∈ (world : Set (Pattern S Nat))) :
    (generatingContext path).plug p ∈ (root : Set (Pattern S Nat)) := by
  induction hpath generalizing p with
  | root => simpa [generatingContext, AppCtx.plug] using hp
  | @tail parent path sigma components i hpath hinterp ih =>
      let args : Fin (S.arity sigma) → Pattern S Nat :=
        Function.update (fun _ => Pattern.tp) i p
      have hargs : ∀ j, args j ∈ (components j : Set (Pattern S Nat)) := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa [args] using hp
        · rw [show args j = Pattern.tp by simp [args, hji]]
          exact CanonicalCarrier.top_mem (components j)
      have happ : Pattern.app sigma args ∈
          (parent : Set (Pattern S Nat)) :=
        (mem_canonicalInterp.mp hinterp) args hargs
      have hout := ih happ
      rw [generatingContext_append, AppCtx.plug_comp,
        generatingStepContext_plug]
      exact hout
end GeneratingPath
end MatchingLogic
