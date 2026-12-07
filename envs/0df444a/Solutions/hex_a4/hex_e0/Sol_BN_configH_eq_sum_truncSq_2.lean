-- Prove2me | solution 2 for BN.configH_eq_sum_truncSq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:56.072488+00:00
-- url     : https://prove2.me/submissions/abd5d965-3ace-4762-bd53-86f90b66fe44

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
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
theorem solution (t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    configH t ρ x i = ∑ j, ρ j * truncSq (t i) (x j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
