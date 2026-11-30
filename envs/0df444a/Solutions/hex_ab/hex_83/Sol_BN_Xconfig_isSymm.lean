-- Prove2me | solution 1 for BN.Xconfig_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:55:21.54789+00:00
-- url     : https://prove2.me/submissions/8f3f7699-390f-4ea3-befc-0132f5d76c22

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}

theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (Xconfig s t ρ x).IsSymm := by
  ext a b
  simp [Xconfig, Matrix.transpose_apply, dotProduct_comm]
