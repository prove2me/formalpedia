-- Prove2me | solution 1 for BN.bhat_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:58.643727+00:00
-- url     : https://prove2.me/submissions/88331595-ea0c-4e2c-b4fc-646f3185e25b

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (x : ℝ) :
    bhat t q x 1 = Real.sqrt 2 * x - Real.sqrt 2 * h1 t q x := by
  simp only [bhat, b, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, v_one, smul_eq_mul]
  simp only [h1]
  calc
    Real.sqrt 2 * x + ∑ i, q i * truncSq (t i) x * (-Real.sqrt 2 * t i)
        = Real.sqrt 2 * x + ∑ i, -Real.sqrt 2 * (q i * t i * truncSq (t i) x) := by
          refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
          ring
    _ = Real.sqrt 2 * x - Real.sqrt 2 * ∑ i, q i * t i * truncSq (t i) x := by
          rw [← Finset.mul_sum]
          ring
end BN
