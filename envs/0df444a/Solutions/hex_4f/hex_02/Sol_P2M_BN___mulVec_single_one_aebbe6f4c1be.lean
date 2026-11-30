-- Prove2me | solution 1 for P2M_BN___mulVec_single_one_aebbe6f4c1be
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:47.758365+00:00
-- url     : https://prove2.me/submissions/75edc572-67c8-4a40-bb9d-e3e355ef9913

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
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_0d.hex_f1.Thm_BN_mulVec_vecMulVec_self
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero


attribute [local simp] BN.cVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution :
    𝒜 t q *ᵥ Pi.single 1 1 =
      Pi.single 1 1 + ∑ i, (q i * (-Real.sqrt 2 * t i)) • v (t i) := by
  unfold 𝒜
  rw [add_mulVec, one_mulVec, sum_mulVec]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_mulVec, mulVec_vecMulVec_self, dotProduct_single, v_one]
  simp [smul_smul, mul_comm]
end BN
