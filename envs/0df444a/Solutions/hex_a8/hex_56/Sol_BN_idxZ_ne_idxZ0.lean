-- Prove2me | solution 1 for BN.idxZ_ne_idxZ0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:30.472895+00:00
-- url     : https://prove2.me/submissions/fe49cbca-32d5-4db7-9559-c9e6c9ee8c0a

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_ca.hex_1b.Thm_BN_idxZ0_ne_idxZ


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
theorem _root_.solution (i : Fin k) :
    (idxZ (p := p) i : ConfigIdx k p) ≠ idxZ0 :=
  (idxZ0_ne_idxZ (p := p) i).symm
end BN
