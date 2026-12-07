-- Prove2me | solution 2 for BN.configVec_z0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:09:09.936943+00:00
-- url     : https://prove2.me/submissions/aae73728-445c-44f6-8bef-a7d4d4a993ac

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
theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    configVec s t ρ x idxZ0 = z0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
