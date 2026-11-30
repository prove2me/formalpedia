-- Prove2me | solution 1 for VerifiedHAMT.SetWithoutValArray.mem_insert_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:10:22.237677+00:00
-- url     : https://prove2.me/submissions/8f2ce102-a05d-4aa7-9329-97e4891bbc30

module
public import Definitions.hex_e0.hex_4f.Def_VerifiedHAMT_SetWithoutValArray_Unique
public import Definitions.hex_c4.hex_56.Def_VerifiedHAMT_SetWithoutValArray_InsertSized
public import Definitions.hex_7c.hex_6e.Def_VerifiedHAMT_SetWithoutValArray_Operations
public import Theorems.hex_e6.hex_59.Thm_VerifiedHAMT_SetWithoutValArray_mem_insert_iff
public import Theorems.hex_a1.hex_a6.Thm_VerifiedHAMT_SetWithoutValArray_Raw_mem_insert_iff

attribute [local simp] VerifiedHAMT.SetWithoutValArray.mem_insert_iff

set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray
variable {α : Type u} [BEq α] [Hashable α]
namespace VerifiedHAMT.SetWithoutValArray
theorem _root_.solution [LawfulBEq α] (set : SetWithoutValArray α) (key : α) :
    key ∈ set.insert key := (mem_insert_iff set key key).mpr (Or.inl rfl)
end VerifiedHAMT.SetWithoutValArray
