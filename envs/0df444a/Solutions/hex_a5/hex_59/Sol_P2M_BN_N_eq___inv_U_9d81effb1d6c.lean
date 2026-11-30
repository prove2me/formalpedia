-- Prove2me | solution 1 for P2M_BN_N_eq___inv_U_9d81effb1d6c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:23:20.682239+00:00
-- url     : https://prove2.me/submissions/0c2ce39a-9e6c-4a8d-b84c-6a5cd8eb6102

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_7e.hex_df.Thm_P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4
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
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (x : ℝ) :
    N t q x = Δ t q * ((𝒜 t q)⁻¹ *ᵥ U t q γ x) 2 := by
  simp only [N, U, mulVec_add, mulVec_smul]
  rw [𝒜_inv_mulVec_Vvec t q hq]
  simp
end BN
