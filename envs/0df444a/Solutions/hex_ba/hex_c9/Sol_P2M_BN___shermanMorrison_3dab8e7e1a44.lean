-- Prove2me | solution 1 for P2M_BN___shermanMorrison_3dab8e7e1a44
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:17.564116+00:00
-- url     : https://prove2.me/submissions/18c39f9c-3644-445c-a3a9-02511dca00f8

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143
import Theorems.hex_e8.hex_b2.Thm_BN_Vvec_dotProduct_single
import Theorems.hex_ed.hex_31.Thm_BN_vecMul_inv_Vvec
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f1.hex_26.Thm_P2M_BN___isUnit_a95a6e36eb65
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
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    𝒦 t q γ =
      (𝒜 t q)⁻¹ - (1 / (γ + a0 t q)) • vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
  set A := 𝒜 t q
  set V := Vvec t q
  set e : Fin 3 → ℝ := Pi.single 0 1
  set c := (1 : ℝ) / (γ + a0 t q)
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det _).mp (𝒜_isUnit t q hq)
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hγa : γ + a0 t q ≠ 0 := γ_add_a0_ne_zero t q γ hq hγ
  have hAe : A *ᵥ e = V := rfl
  have hVA : V ᵥ* A⁻¹ = e := vecMul_inv_Vvec t q hq
  have hVe : V ⬝ᵥ e = a0 t q := Vvec_dotProduct_single t q
  have hKR :
      𝒦Mat t q γ * (A⁻¹ - c • vecMulVec e e) = 1 := by
    unfold 𝒦Mat
    change (A + (1 / γ) • vecMulVec V V) * (A⁻¹ - c • vecMulVec e e) = 1
    rw [mul_sub, add_mul, add_mul, sub_add_eq_sub_sub]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [mul_nonsing_inv _ hAdet, mul_vecMulVec, vecMulVec_mul, vecMulVec_mul_vecMulVec]
    rw [hAe, hVA, hVe, vecMulVec_smul]
    simp only [smul_smul]
    have hcoeff : (1 / γ : ℝ) - c - (1 / γ) * (c * a0 t q) = 0 := by
      simp only [c]
      field_simp [hγ0, hγa]
      ring
    set W := vecMulVec V e
    calc
      (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 / γ) • W - c • W
          - ((1 / γ) * (c * a0 t q)) • W
          = 1 + ((1 / γ) - c) • W - ((1 / γ) * (c * a0 t q)) • W := by
            rw [add_sub_assoc, ← sub_smul]
      _ = 1 + ((1 / γ) - c - (1 / γ) * (c * a0 t q)) • W := by
            rw [add_sub_assoc, ← sub_smul]
      _ = 1 + (0 : ℝ) • W := by rw [hcoeff]
      _ = 1 := by simp
  rw [𝒦]
  exact inv_eq_right_inv hKR
end BN
