-- Prove2me | solution 2 for BN.idxZ0_ne_idxY
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:49:35.004119+00:00
-- url     : https://prove2.me/submissions/dbf27dc7-9bde-4947-85a9-a3f1f57adcb5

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

theorem solution (j : Fin p) : (idxZ0 : ConfigIdx k p) ≠ idxY j := by
  intro h
  have := congrArg (configIdxEquiv k p) h
  simp [idxZ0, idxY] at this

