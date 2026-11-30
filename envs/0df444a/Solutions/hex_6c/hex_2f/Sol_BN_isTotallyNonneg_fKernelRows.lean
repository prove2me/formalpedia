-- Prove2me | solution 1 for BN.isTotallyNonneg_fKernelRows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:11:24.604504+00:00
-- url     : https://prove2.me/submissions/af3dc8b2-ca0b-4666-adc8-c3527c8b119b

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
import Theorems.hex_48.hex_4a.Thm_BN_fKernel_zero
import Theorems.hex_d9.hex_ed.Thm_BN_fKernel_nonneg
import Theorems.hex_a1.hex_56.Thm_BN_fKernel_convexOn
import Theorems.hex_1a.hex_8a.Thm_BN_isTotallyNonneg_convexRowMatrix


set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (x : ℝ) (hx : 0 ≤ x)
    (htmono : Monotone t) (htpos : ∀ i, 0 < t i) :
    IsTotallyNonneg (fKernelRows t x) :=
  isTotallyNonneg_convexRowMatrix (fKernel_convexOn hx) (fKernel_zero hx)
    (fun _s hs ↦ fKernel_nonneg hx hs) htmono htpos
end BN
