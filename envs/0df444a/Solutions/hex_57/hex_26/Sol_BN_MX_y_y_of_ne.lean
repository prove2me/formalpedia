-- Prove2me | solution 1 for BN.MX_y_y_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:28.35993+00:00
-- url     : https://prove2.me/submissions/453e5498-116f-4ce6-a0d6-ea12be1337d7

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_86.hex_1b.Thm_BN_Xconfig_y_y
import Theorems.hex_47.hex_d3.Thm_BN_idxY_injective
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
import Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) {j ℓ : Fin p}
    (hjl : j ≠ ℓ) :
    M (Xconfig s t ρ x) (idxY j) (idxY ℓ) =
      ρ j * ρ ℓ * (1 + x j * x ℓ) ^ 2 := by
  have hidx : (idxY (k := k) j : ConfigIdx k p) ≠ idxY ℓ :=
    fun eq => hjl (idxY_injective eq)
  rw [M_apply_of_ne _ (Xconfig_isSymm s t ρ x) hidx, posPart_apply, Xconfig_y_y]
  have hnn : 0 ≤ Real.sqrt (ρ j) * Real.sqrt (ρ ℓ) * (x j * x ℓ + 1) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (add_nonneg (mul_nonneg (hx j) (hx ℓ)) zero_le_one)
  rw [max_eq_left hnn, mul_pow, mul_pow, Real.sq_sqrt (hρ j).le, Real.sq_sqrt (hρ ℓ).le]
  ring
end BN
