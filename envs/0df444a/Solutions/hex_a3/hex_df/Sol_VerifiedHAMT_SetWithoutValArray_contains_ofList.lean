-- Prove2me | solution 1 for VerifiedHAMT.SetWithoutValArray.contains_ofList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:17:21.895322+00:00
-- url     : https://prove2.me/submissions/18346beb-bdfc-461b-9cb8-c878e4099b5b

module
public import Definitions.hex_e0.hex_4f.Def_VerifiedHAMT_SetWithoutValArray_Unique
public import Definitions.hex_c4.hex_56.Def_VerifiedHAMT_SetWithoutValArray_InsertSized
public import Definitions.hex_7c.hex_6e.Def_VerifiedHAMT_SetWithoutValArray_Operations
public import Theorems.hex_1b.hex_c0.Thm_VerifiedHAMT_SetWithoutValArray_toRaw_ofRaw
public import Theorems.hex_cd.hex_01.Thm_VerifiedHAMT_SetWithoutValArray_ofRaw_toRaw
public import Theorems.hex_2e.hex_f6.Thm_VerifiedHAMT_SetWithoutValArray_size_ofRaw
public import Theorems.hex_47.hex_e5.Thm_VerifiedHAMT_SetWithoutValArray_empty_eq_emptyc
public import Theorems.hex_fa.hex_fe.Thm_VerifiedHAMT_SetWithoutValArray_toRaw_empty
public import Theorems.hex_b0.hex_f8.Thm_VerifiedHAMT_SetWithoutValArray_toRaw_insert
public import Theorems.hex_4d.hex_c9.Thm_VerifiedHAMT_SetWithoutValArray_not_mem_empty
public import Theorems.hex_33.hex_4a.Thm_VerifiedHAMT_SetWithoutValArray_size_empty
public import Theorems.hex_f9.hex_ad.Thm_VerifiedHAMT_SetWithoutValArray_contains_empty
public import Theorems.hex_18.hex_6f.Thm_VerifiedHAMT_SetWithoutValArray_contains_insert
public import Theorems.hex_96.hex_03.Thm_VerifiedHAMT_SetWithoutValArray_contains_insert_self
public import Theorems.hex_e6.hex_59.Thm_VerifiedHAMT_SetWithoutValArray_mem_insert_iff
public import Theorems.hex_4f.hex_bc.Thm_VerifiedHAMT_SetWithoutValArray_mem_insert_self
public import Theorems.hex_06.hex_b6.Thm_VerifiedHAMT_SetWithoutValArray_mem_singleton
public import Theorems.hex_85.hex_8b.Thm_VerifiedHAMT_SetWithoutValArray_mem_ofList
public import Theorems.hex_9e.hex_99.Thm_VerifiedHAMT_SetWithoutValArray_Raw_contains_empty
public import Theorems.hex_ed.hex_da.Thm_VerifiedHAMT_SetWithoutValArray_Raw_contains_eq_true_iff
public import Theorems.hex_be.hex_21.Thm_VerifiedHAMT_SetWithoutValArray_Raw_contains_insert
public import Theorems.hex_c0.hex_89.Thm_VerifiedHAMT_SetWithoutValArray_Raw_contains_insert_self
public import Theorems.hex_a1.hex_a6.Thm_VerifiedHAMT_SetWithoutValArray_Raw_mem_insert_iff
public import Theorems.hex_9e.hex_c5.Thm_VerifiedHAMT_SetWithoutValArray_Raw_not_mem_empty
public import Theorems.hex_17.hex_61.Thm_VerifiedHAMT_not_mem_empty

attribute [local simp] VerifiedHAMT.SetWithoutValArray.toRaw_ofRaw
attribute [local simp] VerifiedHAMT.SetWithoutValArray.ofRaw_toRaw
attribute [local simp] VerifiedHAMT.SetWithoutValArray.size_ofRaw
attribute [local simp] VerifiedHAMT.SetWithoutValArray.empty_eq_emptyc
attribute [local simp] VerifiedHAMT.SetWithoutValArray.toRaw_empty
attribute [local simp] VerifiedHAMT.SetWithoutValArray.toRaw_insert
attribute [local simp] VerifiedHAMT.SetWithoutValArray.not_mem_empty
attribute [local simp] VerifiedHAMT.SetWithoutValArray.size_empty
attribute [local simp] VerifiedHAMT.SetWithoutValArray.contains_empty
attribute [local simp] VerifiedHAMT.SetWithoutValArray.contains_insert
attribute [local simp] VerifiedHAMT.SetWithoutValArray.contains_insert_self
attribute [local simp] VerifiedHAMT.SetWithoutValArray.mem_insert_iff
attribute [local simp] VerifiedHAMT.SetWithoutValArray.mem_insert_self
attribute [local simp] VerifiedHAMT.SetWithoutValArray.mem_singleton
attribute [local simp] VerifiedHAMT.SetWithoutValArray.mem_ofList

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray
variable {α : Type u} [BEq α] [Hashable α]
namespace VerifiedHAMT.SetWithoutValArray
theorem _root_.solution [LawfulBEq α] (keys : List α) (key : α) :
    (ofList keys).contains key = keys.contains key := by
  apply Bool.eq_iff_iff.mpr
  simp only [contains_eq_true_iff, mem_ofList, List.contains_iff_mem]
end VerifiedHAMT.SetWithoutValArray
