-- Prove2me | solution 1 for ThreeSum.LightBandLookup.result_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:34:57.823159+00:00
-- url     : https://prove2.me/submissions/d57f2459-7623-4bdc-b143-6f88d37e5404

import Definitions.hex_cc.hex_68.Def_Submission_ThreeSum_BinarySearch
import Definitions.hex_c9.hex_24.Def_Submission_ThreeSum_LightSubsetAddress
import Definitions.hex_13.hex_49.Def_Submission_ThreeSum_LightBandLookup
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Definitions.hex_c2.hex_b6.Def_WeightedCache3SUM_Alias_f0b9790e2f96cf93
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightBandLookup
open Light ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightBandLookup
theorem _root_.solution (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j) : result lo hi n x ≤ n := by
  unfold result
  cases h : BinarySearch.locate lo hi n x with
  | none => simp
  | some i =>
      have hh := BinarySearch.locate_sound lo hi n x hsorted h
      simp only [Option.map_some,Option.getD_some]
      omega
end ThreeSum.LightBandLookup
