-- Prove2me | solution 2 for VerifiedHAMT.SetWithoutValArray.toRaw_insert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:13.059747+00:00
-- url     : https://prove2.me/submissions/bf912759-46ec-41ba-bd0a-2e073a21cd8c

module
public import Definitions.hex_e0.hex_4f.Def_VerifiedHAMT_SetWithoutValArray_Unique
public import Definitions.hex_c4.hex_56.Def_VerifiedHAMT_SetWithoutValArray_InsertSized
public import Definitions.hex_7c.hex_6e.Def_VerifiedHAMT_SetWithoutValArray_Operations
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray
variable {α : Type u} [BEq α] [Hashable α]
theorem solution [LawfulBEq α] (set : SetWithoutValArray α) (key : α) :
    (set.insert key).toRaw = Raw.insert set.toRaw key := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
