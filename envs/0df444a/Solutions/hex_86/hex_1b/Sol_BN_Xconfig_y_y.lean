-- Prove2me | solution 1 for BN.Xconfig_y_y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:08.771776+00:00
-- url     : https://prove2.me/submissions/35785ce3-e172-497f-babd-4f7fe03ee125

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_5a.hex_69.Thm_BN_yVec_dot_yVec
import Theorems.hex_a9.hex_fc.Thm_BN_Xconfig_apply
import Theorems.hex_72.hex_85.Thm_BN_configVec_y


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
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j ℓ : Fin p) :
    Xconfig s t ρ x (idxY j) (idxY ℓ) =
      Real.sqrt (ρ j) * Real.sqrt (ρ ℓ) * (x j * x ℓ + 1) := by
  rw [Xconfig_apply, configVec_y, configVec_y, yVec_dot_yVec]
end BN
