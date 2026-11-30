-- Prove2me | solution 1 for BN.kernel_gram_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:07:42.925354+00:00
-- url     : https://prove2.me/submissions/ac1a7e16-40ef-49c5-bbbc-40b8e0d12981

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_08.hex_10.Thm_P2M_BN___factor_0f5870720006
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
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
theorem _root_.solution {κ : Type*} [Fintype κ] [DecidableEq κ]
    (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) (x : κ → ℝ) :
    (fun j ℓ ↦ U t q γ (x j) ⬝ᵥ 𝒦 t q γ *ᵥ U t q γ (x ℓ)) =
      kernelCoeffN t q • vecMulVec (fun j ↦ N t q (x j)) (fun j ↦ N t q (x j)) +
        kernelCoeffP t q • vecMulVec (fun j ↦ P t q (x j)) (fun j ↦ P t q (x j)) +
          kernelCoeffZ t q γ •
            vecMulVec (fun j ↦ Z t q γ (x j)) (fun j ↦ Z t q γ (x j)) := by
  ext j ℓ
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    kernelCoeffN, kernelCoeffP, kernelCoeffZ]
  rw [𝒦_factor t q γ hq hγ (x j) (x ℓ)]
  ring
end BN
