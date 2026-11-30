-- Prove2me | solution 1 for P2M_BN_dotProduct___eq_inv___aa301d51e472
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:39:29.619026+00:00
-- url     : https://prove2.me/submissions/7ac1cda9-df2c-402c-9d06-6f2c8a637302

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_0d.hex_f1.Thm_BN_mulVec_vecMulVec_self
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143
import Theorems.hex_ba.hex_c9.Thm_P2M_BN___shermanMorrison_3dab8e7e1a44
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
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ)
    (z w : Fin 3 → ℝ) :
    z ⬝ᵥ 𝒦 t q γ *ᵥ w =
      z ⬝ᵥ (𝒜 t q)⁻¹ *ᵥ w - z 0 * w 0 / (γ + a0 t q) := by
  have hγa : γ + a0 t q ≠ 0 := γ_add_a0_ne_zero t q γ hq hγ
  rw [𝒦_shermanMorrison t q γ hq hγ]
  rw [sub_mulVec, smul_mulVec, mulVec_vecMulVec_self, dotProduct_sub, dotProduct_smul]
  simp [single_dotProduct, smul_eq_mul]
  field_simp [hγa]
end BN
