-- Prove2me | solution 1 for BN.Xconfig_z0_z
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:55:23.127296+00:00
-- url     : https://prove2.me/submissions/3bd653a5-14c5-4b21-aa6f-9cfa8cb764b5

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

theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    Xconfig s t ρ x idxZ0 (idxZ i) = -Real.sqrt (s i) := by
  simp [Xconfig, configVec, idxZ0, idxZ, z0, zVec, dotProduct, Fin.sum_univ_two]
