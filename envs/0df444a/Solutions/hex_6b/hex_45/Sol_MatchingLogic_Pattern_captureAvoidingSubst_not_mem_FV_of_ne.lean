-- Prove2me | solution 1 for MatchingLogic.Pattern.captureAvoidingSubst_not_mem_FV_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:27:38.495059+00:00
-- url     : https://prove2.me/submissions/90656a1d-2f27-4738-995f-d0288a8f2e4b

module
public import Definitions.hex_f2.hex_f7.Def_LeanPool_MatchingLogic_EntryIII_CaptureAvoiding
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_f0.hex_4f.Def_LeanPool_MatchingLogic_EntryIII_WitnessPush
public import Theorems.hex_3f.hex_48.Thm_MatchingLogic_Pattern_substVar_not_mem_FV_of_ne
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
public import Theorems.hex_a6.hex_39.Thm_MatchingLogic_Pattern_AlphaEq_symm
public import Theorems.hex_68.hex_c2.Thm_MatchingLogic_Pattern_fresh_not_mem_allVars
public import Theorems.hex_30.hex_bb.Thm_MatchingLogic_Pattern_substVar_source_not_mem_FV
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


section
@[expose] public section
namespace MatchingLogic
variable {S : Signature}
namespace Pattern
private theorem avoidBinder_not_mem_FV {y z : Nat} {p : Pattern S Nat}
    (hzp : z ∉ FV p) : z ∉ FV (avoidBinder y p) := by
  induction p with
  | var a => simpa [avoidBinder] using hzp
  | bot => simp [avoidBinder]
  | app sigma args ih =>
      simp only [avoidBinder, FV_app, Set.mem_iUnion, not_exists] at hzp ⊢
      exact fun i => ih i (hzp i)
  | imp p q ihp ihq =>
      simp only [avoidBinder, FV_imp, Set.mem_union, not_or] at hzp ⊢
      exact ⟨ihp hzp.1, ihq hzp.2⟩
  | ex a p ih =>
      simp only [avoidBinder]
      split
      · rename_i hay
        subst a
        let q := avoidBinder y p
        let w := (Pattern.ex y q).fresh
        have hwy : w ≠ y := by
          intro h
          apply (Pattern.ex y q).fresh_not_mem_allVars
          simp [w, h, Pattern.allVars]
        by_cases hzw : z = w
        · intro hzmem
          exact hzmem.2 hzw
        · by_cases hzy : z = y
          · subst z
            intro hzmem
            exact (substVar_source_not_mem_FV q (Ne.symm hwy)) hzmem.1
          · have hzbody : z ∉ FV p := by
              simpa [FV_ex, hzy] using hzp
            have hzq : z ∉ FV q := ih hzbody
            intro hzmem
            exact (substVar_not_mem_FV_of_ne (x := y) (y := w) hzw hzq) hzmem.1
      · rename_i hay
        by_cases hza : z = a
        · simp [FV_ex, hza]
        · have hzbody : z ∉ FV p := by
            simpa [FV_ex, hza] using hzp
          simpa [FV_ex, hza] using ih hzbody
end Pattern
namespace Pattern
end Pattern
end MatchingLogic
end
end

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
open MatchingLogic.Pattern
namespace MatchingLogic.Pattern
theorem _root_.solution {x y z : Nat}
    {p : Pattern S Nat} (hzy : z ≠ y) (hzp : z ∉ FV p) :
    z ∉ FV (captureAvoidingSubst x y p) := by
  exact substVar_not_mem_FV_of_ne hzy (avoidBinder_not_mem_FV hzp)
end MatchingLogic.Pattern
