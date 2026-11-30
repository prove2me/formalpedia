-- Prove2me | solution 1 for BN.submatrix_elim_eq_fromBlocks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:56:04.599041+00:00
-- url     : https://prove2.me/submissions/b5095f24-3741-4f49-9cd0-929778c90feb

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (A : Matrix ι ι ℝ) (e : Fin r → ι) (α j : ι) :
    A.submatrix (Sum.elim e fun _ : Fin 1 ↦ α) (Sum.elim e fun _ : Fin 1 ↦ j) =
      fromBlocks (A.submatrix e e) (A.submatrix e fun _ : Fin 1 ↦ j)
        (A.submatrix (fun _ : Fin 1 ↦ α) e)
        (A.submatrix (fun _ : Fin 1 ↦ α) fun _ : Fin 1 ↦ j) := by
  ext i k
  cases i <;> cases k <;> rfl
end BN
