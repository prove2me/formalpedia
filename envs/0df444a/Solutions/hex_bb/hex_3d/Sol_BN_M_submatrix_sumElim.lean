-- Prove2me | solution 1 for BN.M_submatrix_sumElim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:55:51.628357+00:00
-- url     : https://prove2.me/submissions/fcbffa4f-a462-428e-b55c-1ec5cacf0e5d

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
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (M (Xconfig s t ρ x)).submatrix
        (Sum.elim (elimEEmbed (p := p)) (elimT (k := k)))
        (Sum.elim (elimEEmbed (p := p)) (elimT (k := k))) =
      fromBlocks (elimEE s t ρ x) (elimET s t ρ x)
        (elimTE s t ρ x) (elimTT s t ρ x) := by
  ext i j
  cases i <;> cases j <;> rfl
end BN
