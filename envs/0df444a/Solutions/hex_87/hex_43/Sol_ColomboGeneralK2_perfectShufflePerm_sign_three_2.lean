-- Prove2me | solution 2 for ColomboGeneralK2.perfectShufflePerm_sign_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:28.161324+00:00
-- url     : https://prove2.me/submissions/6be1b608-3b96-4ee5-8b1b-d6e5c0142c89

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
theorem solution :
    Equiv.Perm.sign (perfectShufflePerm 3) = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
