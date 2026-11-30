-- Prove2me | solution 1 for BN.sub_edge_z0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:27:27.849147+00:00
-- url     : https://prove2.me/submissions/cf0db509-5ff5-46c3-b4d5-268d9e8a54ab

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
import Theorems.hex_fb.hex_46.Thm_BN_sub_single_apply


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
theorem _root_.solution (i : Fin k) (α : ConfigIdx k p) :
    (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i)) α =
      if α = idxZ0 then (1 : ℝ) else if α = idxZ i then -1 else 0 :=
  sub_single_apply (idxZ0_ne_idxZ (p := p) i) α
end BN
