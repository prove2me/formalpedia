-- Prove2me | solution 2 for BN.idxY_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:58.663485+00:00
-- url     : https://prove2.me/submissions/39589ddf-335f-4bae-aef3-d6a302afe7b6

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
theorem solution (j : Fin p) : (idxY (k := k) j).val = k + 1 + j.val := by 
  rfl
