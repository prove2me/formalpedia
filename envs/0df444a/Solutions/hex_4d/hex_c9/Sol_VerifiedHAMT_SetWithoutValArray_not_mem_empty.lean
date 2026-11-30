-- Prove2me | solution 1 for VerifiedHAMT.SetWithoutValArray.not_mem_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T08:09:31.195004+00:00
-- url     : https://prove2.me/submissions/b1df0858-0509-483b-8563-813581d4e480

module
public import Definitions.hex_e0.hex_4f.Def_VerifiedHAMT_SetWithoutValArray_Unique
public import Definitions.hex_c4.hex_56.Def_VerifiedHAMT_SetWithoutValArray_InsertSized
public import Definitions.hex_7c.hex_6e.Def_VerifiedHAMT_SetWithoutValArray_Operations
public import Theorems.hex_9e.hex_c5.Thm_VerifiedHAMT_SetWithoutValArray_Raw_not_mem_empty
public import Theorems.hex_17.hex_61.Thm_VerifiedHAMT_not_mem_empty


set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray
variable {α : Type u} [BEq α] [Hashable α]
namespace VerifiedHAMT.SetWithoutValArray
theorem _root_.solution (key : α) : key ∉ (∅ : SetWithoutValArray α) :=
  Raw.not_mem_empty key
end VerifiedHAMT.SetWithoutValArray
