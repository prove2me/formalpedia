-- Prove2me | solution 1 for BN.not_lt_idxZ0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:19:57.900625+00:00
-- url     : https://prove2.me/submissions/922b0d4d-fab2-4112-9417-df939b1619f3

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_3f.hex_b8.Thm_BN_idxZ0_eq

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (α : ConfigIdx k p) : ¬ α < idxZ0 := by
  rw [idxZ0_eq]
  exact Fin.not_lt_zero α
end BN
