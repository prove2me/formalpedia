-- Prove2me | solution 2 for ColomboGeneralK2.perfectShufflePerm_sign_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:17.419026+00:00
-- url     : https://prove2.me/submissions/8b651c74-d636-4758-89c7-c1f67d40c1d2

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
theorem solution :
    Equiv.Perm.sign (perfectShufflePerm 1) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
