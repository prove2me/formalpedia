-- Prove2me | solution 2 for BN.fKernel_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:49:30.160882+00:00
-- url     : https://prove2.me/submissions/91213a7b-7112-4302-b7b7-a7dc0ad5f9d3

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem solution {x t : ℝ} (htx : t ≤ x) : fKernel x t = t ^ 2 := by
  unfold fKernel
  rw [max_eq_right (by linarith : t - x ≤ 0)]
  ring

