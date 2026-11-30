-- Prove2me | solution 1 for BN.W_isTotallyNonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:28:48.356261+00:00
-- url     : https://prove2.me/submissions/aa81b91d-eb10-42a3-818f-4aed0d3f8b71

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
import Theorems.hex_6c.hex_2f.Thm_BN_isTotallyNonneg_fKernelRows
import Theorems.hex_9f.hex_f7.Thm_BN_isTotallyNonneg_sqRows
import Theorems.hex_03.hex_70.Thm_BN_W_eq_mul_transpose
import Theorems.hex_6d.hex_29.Thm_BN_IsTotallyNonneg_mul_transpose


set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (x : ℝ) (hx : 0 ≤ x)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    IsTotallyNonneg (W t x) := by
  rw [W_eq_mul_transpose]
  exact (isTotallyNonneg_fKernelRows t x hx htmono htpos).mul_transpose
    (isTotallyNonneg_sqRows t htmono htpos)
end BN
