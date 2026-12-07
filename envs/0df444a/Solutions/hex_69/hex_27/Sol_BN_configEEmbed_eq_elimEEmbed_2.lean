-- Prove2me | solution 2 for BN.configEEmbed_eq_elimEEmbed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:17.56011+00:00
-- url     : https://prove2.me/submissions/e60133f4-57f0-4a93-9487-df8267892b9b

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
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
theorem solution :
    (configEEmbed : Option (Fin k) → ConfigIdx k p) = elimEEmbed := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
