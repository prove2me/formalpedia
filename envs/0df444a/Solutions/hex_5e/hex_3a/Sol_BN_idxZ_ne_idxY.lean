-- Prove2me | solution 1 for BN.idxZ_ne_idxY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:09.098948+00:00
-- url     : https://prove2.me/submissions/ff1cfb1b-d5b5-4d70-baac-ad06f935a8ef

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_bd.hex_d5.Thm_BN_idxZ_lt_idxY

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (i : Fin k) (j : Fin p) : idxZ i ≠ (idxY j : ConfigIdx k p) :=
  (idxZ_lt_idxY i j).ne
end BN
