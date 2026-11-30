-- Prove2me | solution 1 for BN.elimEEmbed_ne_elimT
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:27:21.115584+00:00
-- url     : https://prove2.me/submissions/4d147657-589e-45d5-ac3d-e2f81f2766bb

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
import Theorems.hex_75.hex_39.Thm_BN_idxZ0_ne_idxY
import Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (a : Option (Fin k)) (j : Fin p) :
    elimEEmbed (p := p) a ≠ elimT (k := k) j := by
  cases a with
  | none => exact idxZ0_ne_idxY j
  | some i => exact idxZ_ne_idxY i j
end BN
