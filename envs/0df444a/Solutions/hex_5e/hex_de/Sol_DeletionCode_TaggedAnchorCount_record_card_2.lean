-- Prove2me | solution 2 for DeletionCode.TaggedAnchorCount.record_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:28.177494+00:00
-- url     : https://prove2.me/submissions/63cfc24d-a853-42e8-942f-558e0916ec73

import Definitions.hex_b2.hex_96.Def_DeletionCode_CloseAnchorCount
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Definitions.hex_b1.hex_59.Def_DeletionCode_TaggedAnchorCount
set_option autoImplicit true
open DeletionCode DeletionCode.TaggedAnchorCount
theorem solution (n r : ℕ) : Fintype.card (Record n r) = n ^ r * 4 ^ r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
