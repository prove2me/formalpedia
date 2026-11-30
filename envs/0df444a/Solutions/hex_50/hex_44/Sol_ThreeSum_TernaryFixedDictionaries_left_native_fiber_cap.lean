-- Prove2me | solution 1 for ThreeSum.TernaryFixedDictionaries.left_native_fiber_cap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:10:39.5757+00:00
-- url     : https://prove2.me/submissions/1d586399-e060-4bc2-bf7f-9373cdc6cf07

import Definitions.hex_b5.hex_47.Def_Submission_ThreeSum_TernaryGlobalEncoding
import Definitions.hex_df.hex_51.Def_Submission_ThreeSum_LightFixedRadixDictionary
import Definitions.hex_5d.hex_59.Def_Submission_ThreeSum_TernaryFixedDictionaries
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_7f.hex_26.Thm_ThreeSum_TernaryJointType_fieldWord_injective
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryFixedDictionaries
open Finset TernaryJointType TernaryCoverLocal TernaryGlobalEncoding RadixKeyLists Light
variable {L p : ℕ} [Fact p.Prime] {α π : DigitType}
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace ThreeSum.TernaryFixedDictionaries
theorem _root_.solution (maps : I → TernaryCoverHashes.Coordinate (Fin L) → ZMod p)
    (B : ℕ) (hp : 2 < p) (a : ZMod p) :
    (leftNativeFiber (α := α) maps B a).card ≤ Fintype.card I*B := by
  classical
  have hi (i : I) : ((leftNativeFiber (α := α) maps B a).filter fun r => r.1 = i).card ≤ B := by
    let F := (leftNativeFiber (α := α) maps B a).filter fun r => r.1 = i
    by_cases hz : F.card = 0
    · change F.card ≤ B
      rw [hz]
      exact Nat.zero_le B
    obtain ⟨r0,hr0⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hr0,hi0⟩ := mem_filter.mp hr0
    have hdata := (mem_filter.mp hr0).2
    have hb : TernaryCoverTrimming.bucketSize (fieldVertices L p α)
        TernaryCoverHashes.leftVector (maps i) a ≤ B := by
      have h := hdata.1
      change TernaryCoverTrimming.bucketSize (fieldVertices L p α)
        TernaryCoverHashes.leftVector (maps r0.1) (leftNative maps r0) ≤ B at h
      simpa [hi0,hdata.2] using h
    have hc : F.card ≤ TernaryCoverTrimming.bucketSize (fieldVertices L p α)
        TernaryCoverHashes.leftVector (maps i) a := by
      unfold TernaryCoverTrimming.bucketSize
      apply card_le_card_of_injOn (fun r : SourceRecord L α I => fieldWord p r.2.val)
      · intro r hr
        obtain ⟨hr,hri⟩ := mem_filter.mp hr
        have hn := (mem_filter.mp hr).2.2
        apply mem_filter.mpr
        refine ⟨?_,?_⟩
        · exact mem_image.mpr ⟨r.2.val,r.2.property,rfl⟩
        · simpa [leftNative,hri] using hn
      · intro r hr t ht h
        apply Prod.ext
        · exact (mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm
        · apply Subtype.ext
          exact fieldWord_injective hp h
    exact hc.trans hb
  calc
    _ = ∑ i : I, ((leftNativeFiber (α := α) maps B a).filter fun r => r.1 = i).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _i : I, B := sum_le_sum (fun i _ => hi i)
    _ = _ := by simp
end ThreeSum.TernaryFixedDictionaries
