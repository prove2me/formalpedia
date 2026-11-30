-- Prove2me | solution 1 for BN.Vvec_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:35:28.631075+00:00
-- url     : https://prove2.me/submissions/f998b9ab-9715-4994-8ea9-3e01ba5231e7

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_16.hex_b6.Thm_P2M_BN___10_31fa46cf0d1f


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution : Vvec t q 1 = -Real.sqrt 2 * m t q 1 := by
  rw [Vvec, mulVec_single_one, col_apply, 𝒜_10]
end BN
