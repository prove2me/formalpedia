-- Prove2me | solution 1 for BN.idxY_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:10:42.28406+00:00
-- url     : https://prove2.me/submissions/d844cb2e-c409-4ad6-9a5e-7d7f277d052f

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (j : Fin p) : (idxY (k := k) j).val = k + 1 + j.val := by
  simp [idxY, configIdxEquiv]
end BN
