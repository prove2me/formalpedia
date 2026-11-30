-- Prove2me | solution 1 for MatchingLogic.generated_singleton_variables
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:32:56.812121+00:00
-- url     : https://prove2.me/submissions/2126db32-bbb7-49d9-a3e9-584de86b3c6f

module
public import Definitions.hex_d0.hex_6b.Def_LeanPool_MatchingLogic_EntryIII_CanonicalCore
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_df.hex_ae.Def_LeanPool_MatchingLogic_EntryIII_Generated
public import Theorems.hex_e9.hex_7f.Thm_MatchingLogic_AppCtx_plug_comp
public import Theorems.hex_61.hex_43.Thm_MatchingLogic_canonicalStep_iff
public import Theorems.hex_96.hex_ad.Thm_MatchingLogic_GeneratedCarrier_isMCS
public import Theorems.hex_a8.hex_81.Thm_MatchingLogic_mem_generatedInterp
public import Theorems.hex_93.hex_d9.Thm_MatchingLogic_generatedModel_interp
public import Theorems.hex_66.hex_18.Thm_MatchingLogic_generatingStepContext_plug
public import Theorems.hex_b4.hex_fa.Thm_MatchingLogic_generatingContext_nil
public import Theorems.hex_47.hex_92.Thm_MatchingLogic_Generated_exists_generatingPath
public import Theorems.hex_9e.hex_af.Thm_MatchingLogic_GeneratingPath_plug_mem_root
public import Theorems.hex_78.hex_a9.Thm_MatchingLogic_CanonicalCarrier_coe_mk
public import Theorems.hex_b1.hex_22.Thm_MatchingLogic_CanonicalCarrier_isMCS
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_a2.hex_77.Thm_MatchingLogic_IsMCS_and_mem_iff
public import Theorems.hex_91.hex_67.Thm_MatchingLogic_IsMCS_mem_of_provable_empty
public import Theorems.hex_98.hex_40.Thm_MatchingLogic_IsMCS_mp_mem
public import Theorems.hex_b4.hex_e9.Thm_MatchingLogic_IsMCS_neg_mem_iff_not_mem
public import Theorems.hex_b6.hex_82.Thm_MatchingLogic_LocProvable_mp
public import Theorems.hex_b5.hex_e9.Thm_MatchingLogic_LocProvable_of_mem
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
section
@[expose] public section
namespace MatchingLogic
open Set
variable {S : Signature}
noncomputable section
namespace AppCtx
end AppCtx
namespace GeneratedCarrier
end GeneratedCarrier
private theorem subset_of_shared_var_and_paths
    (root left right : CanonicalCarrier S)
    {leftPath rightPath : List (Coord S)}
    (hleftPath : GeneratingPath root left leftPath)
    (hrightPath : GeneratingPath root right rightPath)
    {x : Nat} (hxleft : Pattern.var x ∈ (left : Set (Pattern S Nat)))
    (hxright : Pattern.var x ∈ (right : Set (Pattern S Nat))) :
    (left : Set (Pattern S Nat)) ⊆ (right : Set (Pattern S Nat)) := by
  intro p hp
  by_contra hnright
  have hntp : Pattern.nt p ∈ (right : Set (Pattern S Nat)) :=
    (CanonicalCarrier.isMCS right).neg_mem_iff_not_mem.mpr hnright
  have hleftAnd : Pattern.and (.var x) p ∈
      (left : Set (Pattern S Nat)) :=
    (CanonicalCarrier.isMCS left).and_mem_iff.mpr ⟨hxleft, hp⟩
  have hrightAnd : Pattern.and (.var x) (Pattern.nt p) ∈
      (right : Set (Pattern S Nat)) :=
    (CanonicalCarrier.isMCS right).and_mem_iff.mpr ⟨hxright, hntp⟩
  have hleftRoot := hleftPath.plug_mem_root hleftAnd
  have hrightRoot := hrightPath.plug_mem_root hrightAnd
  have hsingle : Provable (∅ : Set (Pattern S Nat))
      (.imp ((generatingContext leftPath).plug (Pattern.and (.var x) p))
        (Pattern.nt
          ((generatingContext rightPath).plug
            (Pattern.and (.var x) (Pattern.nt p))))) :=
    Provable.singleton (generatingContext leftPath) (generatingContext rightPath)
  have hsingleRoot :=
    (CanonicalCarrier.isMCS root).mem_of_provable_empty hsingle
  have hnotRight :=
    (CanonicalCarrier.isMCS root).mp_mem hleftRoot hsingleRoot
  exact (CanonicalCarrier.isMCS root).1
    ((LocProvable.of_mem hrightRoot).mp (LocProvable.of_mem hnotRight))
end
end MatchingLogic
end
end

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
open Set
variable {S : Signature}
noncomputable section
attribute [local instance] MatchingLogic.instDecidableEqPatternNatGenerated
namespace MatchingLogic
theorem _root_.solution (root : CanonicalCarrier S)
    {left right : CanonicalCarrier S}
    (hleft : Generated root left) (hright : Generated root right)
    {x : Nat} (hxleft : Pattern.var x ∈ (left : Set (Pattern S Nat)))
    (hxright : Pattern.var x ∈ (right : Set (Pattern S Nat))) :
    left = right := by
  obtain ⟨leftPath, hleftPath⟩ := hleft.exists_generatingPath
  obtain ⟨rightPath, hrightPath⟩ := hright.exists_generatingPath
  apply Subtype.ext
  exact Set.Subset.antisymm
    (subset_of_shared_var_and_paths root left right hleftPath hrightPath hxleft hxright)
    (subset_of_shared_var_and_paths root right left hrightPath hleftPath hxright hxleft)
end MatchingLogic
