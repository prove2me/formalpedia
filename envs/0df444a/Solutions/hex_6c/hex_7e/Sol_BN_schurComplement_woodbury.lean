-- Prove2me | solution 1 for BN.schurComplement_woodbury
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:31:09.051322+00:00
-- url     : https://prove2.me/submissions/84886344-0db7-4415-b827-4d96786b268f

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_48.hex_8c.Thm_BN_one_sub_transpose_mul_inv_mul
import Theorems.hex_da.hex_b4.Thm_BN_schurComplement_diag_add_mul

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {ε τ : Type*}
    [Fintype ε] [DecidableEq ε] [Fintype τ] [DecidableEq τ]
    (LEE : Matrix ε ε R) (Lred : Matrix τ τ R)
    (FE : Matrix ε κ R) (U : Matrix τ κ R)
    (hLEE : IsUnit LEE) (hW : IsUnit (1 + FEᵀ * LEE⁻¹ * FE)) :
    (Lred + U * Uᵀ) - U * FEᵀ * (LEE + FE * FEᵀ)⁻¹ * FE * Uᵀ =
      Lred + U * (1 + FEᵀ * LEE⁻¹ * FE)⁻¹ * Uᵀ := by
  rw [schurComplement_diag_add_mul, one_sub_transpose_mul_inv_mul LEE FE hLEE hW]
end BN
