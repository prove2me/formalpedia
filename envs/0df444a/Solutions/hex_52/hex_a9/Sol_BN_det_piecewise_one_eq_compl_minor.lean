-- Prove2me | solution 1 for BN.det_piecewise_one_eq_compl_minor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:17:47.905911+00:00
-- url     : https://prove2.me/submissions/964b50ce-b42d-4c5e-b06e-dceaf958a365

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
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (S : Finset n) :
    (of (Sᶜ.piecewise A.row (1 : Matrix n n ℝ).row)).det =
      (A.submatrix (Subtype.val : {x // x ∈ Sᶜ} → n) Subtype.val).det :=
  det_piecewise_one_eq_submatrix_det A Sᶜ
end BN
