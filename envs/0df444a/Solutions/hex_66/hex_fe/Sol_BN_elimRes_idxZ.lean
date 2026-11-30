-- Prove2me | solution 1 for BN.elimRes_idxZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:51:14.449346+00:00
-- url     : https://prove2.me/submissions/76363bd3-d343-4ff2-b62a-bcbc2bb47aea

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
import Theorems.hex_71.hex_c2.Thm_BN_schurComplementEntry_submatrix
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j β : Fin k) :
    elimRes s t ρ x j (idxZ β) =
      schurComplementEntry
        ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))
        (Fin.castLE (Nat.le_of_lt j.isLt)) β j :=
  (schurComplementEntry_submatrix (M (Xconfig s t ρ x)) (idxZ (p := p))
    (Fin.castLE (Nat.le_of_lt j.isLt)) β j).symm
end BN
