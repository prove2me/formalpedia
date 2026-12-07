-- Prove2me | solution 2 for VerifiedHAMT.SetWithoutValArray.empty_eq_emptyc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:31.324299+00:00
-- url     : https://prove2.me/submissions/df4a0625-e320-452d-ad57-8d901bf17cf0

module
public import Definitions.hex_e0.hex_4f.Def_VerifiedHAMT_SetWithoutValArray_Unique
public import Definitions.hex_c4.hex_56.Def_VerifiedHAMT_SetWithoutValArray_InsertSized
public import Definitions.hex_7c.hex_6e.Def_VerifiedHAMT_SetWithoutValArray_Operations
set_option autoImplicit true
@[expose] public section
public section
open VerifiedHAMT VerifiedHAMT.SetWithoutValArray
variable {α : Type u} [BEq α] [Hashable α]
theorem solution : (empty : SetWithoutValArray α) = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
