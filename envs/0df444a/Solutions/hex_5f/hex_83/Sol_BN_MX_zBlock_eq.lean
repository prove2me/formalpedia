-- Prove2me | solution 1 for BN.MX_zBlock_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:27:13.121569+00:00
-- url     : https://prove2.me/submissions/68249472-2256-4745-b879-c5c96a1f5fb2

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
import Theorems.hex_94.hex_fe.Thm_BN_zVec_dot_sq
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_1b.hex_7d.Thm_BN_MX_z_z


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) :
    (M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)) =
      (of fun i h ↦ (zVec s t i ⬝ᵥ zVec s t h) ^ 2) +
        diagonal fun i ↦ s i * configD t ρ x i := by
  ext i h
  rw [submatrix_apply, Matrix.add_apply, of_apply, diagonal_apply,
    MX_z_z s t ρ x hs ht hρ, zVec_dot_sq s t hs]
end BN
