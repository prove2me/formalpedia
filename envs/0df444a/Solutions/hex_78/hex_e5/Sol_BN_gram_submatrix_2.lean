-- Prove2me | solution 2 for BN.gram_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:00.723347+00:00
-- url     : https://prove2.me/submissions/517e9403-7c62-441b-9396-bd077f5555b5

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
theorem solution {ι : Type*} (z : n → Fin 2 → ℝ) (e : ι → n) :
    (gram z).submatrix e e = gram (z ∘ e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
