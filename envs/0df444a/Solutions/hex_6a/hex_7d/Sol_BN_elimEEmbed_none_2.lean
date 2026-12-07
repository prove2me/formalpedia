-- Prove2me | solution 2 for BN.elimEEmbed_none
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:14.259555+00:00
-- url     : https://prove2.me/submissions/528817d5-0461-4b24-b5bd-6e2545f3cb5f

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
theorem solution : elimEEmbed (p := p) (none : Option (Fin k)) = idxZ0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
