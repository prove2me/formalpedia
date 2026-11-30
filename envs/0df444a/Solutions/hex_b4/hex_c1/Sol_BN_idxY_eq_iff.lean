-- Prove2me | solution 1 for BN.idxY_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:16:34.819712+00:00
-- url     : https://prove2.me/submissions/2be6c0e5-9132-4163-a9ee-2d0273cc51b4

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_47.hex_d3.Thm_BN_idxY_injective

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
theorem _root_.solution {j ℓ : Fin p} :
    (idxY (k := k) j : ConfigIdx k p) = idxY ℓ ↔ j = ℓ :=
  ⟨idxY_injective, fun h => h ▸ rfl⟩
end BN
