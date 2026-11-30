-- Prove2me | solution 1 for BN.idxZ_lt_idxY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:20:41.989233+00:00
-- url     : https://prove2.me/submissions/f1d5eae3-0e48-4aec-bcf5-2edee0a2f5b9

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_e2.hex_a3.Thm_BN_idxZ_val
import Theorems.hex_92.hex_80.Thm_BN_idxY_val
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (i : Fin k) (j : Fin p) : idxZ i < (idxY j : ConfigIdx k p) := by
  rw [Fin.lt_def]
  simp [idxZ_val, idxY_val]
  omega
end BN
