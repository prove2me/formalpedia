-- Prove2me | solution 1 for P2M_BN__Mat_zero_one_b0fb2291dce9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:42:07.687143+00:00
-- url     : https://prove2.me/submissions/076aa754-288c-4403-9f47-2f205646f009

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_46.hex_68.Thm_BN_Vvec_one
import Theorems.hex_8f.hex_5a.Thm_BN_Vvec_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_fa.hex_77.Thm_P2M_BN___01_2071474d586f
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
theorem _root_.solution (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 0 1 = -Real.sqrt 2 * m t q 1 * (γ + a0 t q) / γ := by
  unfold 𝒦Mat
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, 𝒜_01, Vvec_one, Vvec_zero,
    smul_eq_mul]
  field_simp [hγ.ne']
  ring
end BN
