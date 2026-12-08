-- Prove2me | solution 3 for BN.cVec_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:09.246065+00:00
-- url     : https://prove2.me/submissions/3ba5c741-1fb9-4983-a485-3342d0ee1d38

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
theorem solution (ti x : ℝ) : cVec ti x 1 = -Real.sqrt 2 * ti := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cVec; try unfold Real.sqrt; first | rfl | simp_all | ring | omega | grind | aesop)
