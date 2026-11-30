-- Prove2me | solution 1 for P2M_BN_leading2_mul_schur_inv___0b6494ca72f5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:22:07.040139+00:00
-- url     : https://prove2.me/submissions/042acb0e-3dff-47bd-b6cf-2b9198fb5bdd

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_b7.hex_89.Thm_P2M_BN_inv___two_two_f1bdba7b7460
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f1.hex_26.Thm_P2M_BN___isUnit_a95a6e36eb65
import Theorems.hex_f8.hex_9a.Thm_P2M_BN___pos_f07458b89e97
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
theorem _root_.solution (hq : ∀ i, 0 < q i) :
    (𝒜 t q).submatrix Fin.castSucc Fin.castSucc *
        Matrix.of (fun i j : Fin 2 ↦
          (𝒜 t q)⁻¹ i.castSucc j.castSucc -
            (𝒜 t q)⁻¹ i.castSucc 2 * (𝒜 t q)⁻¹ 2 j.castSucc /
              (𝒜 t q)⁻¹ 2 2) =
      1 := by
  have h22 : (𝒜 t q)⁻¹ 2 2 ≠ 0 := by
    rw [inv_𝒜_two_two t q hq]
    exact div_ne_zero (D2_pos t q hq).ne' (Δ_pos t q hq).ne'
  have hAA : 𝒜 t q * (𝒜 t q)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (𝒜_isUnit t q hq))
  ext i j
  have hi : (i.castSucc : Fin 3) ≠ 2 := by
    fin_cases i <;> decide
  have hrow (k : Fin 3) :
      𝒜 t q i.castSucc 0 * (𝒜 t q)⁻¹ 0 k + 𝒜 t q i.castSucc 1 * (𝒜 t q)⁻¹ 1 k =
        (if i.castSucc = k then (1 : ℝ) else 0) - 𝒜 t q i.castSucc 2 * (𝒜 t q)⁻¹ 2 k := by
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i.castSucc k) hAA
    simp only [mul_apply, one_apply, Fin.sum_univ_three] at hentry
    linarith
  have hR := hrow j.castSucc
  have h2 := hrow 2
  simp only [hi, ↓reduceIte] at h2
  have hgoal :
      𝒜 t q i.castSucc 0 *
          ((𝒜 t q)⁻¹ 0 j.castSucc -
            (𝒜 t q)⁻¹ 0 2 * (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2) +
        𝒜 t q i.castSucc 1 *
          ((𝒜 t q)⁻¹ 1 j.castSucc -
            (𝒜 t q)⁻¹ 1 2 * (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2) =
        if i.castSucc = j.castSucc then (1 : ℝ) else 0 := by
    have hexpand :
        𝒜 t q i.castSucc 0 *
            ((𝒜 t q)⁻¹ 0 j.castSucc -
              (𝒜 t q)⁻¹ 0 2 * (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2) +
          𝒜 t q i.castSucc 1 *
            ((𝒜 t q)⁻¹ 1 j.castSucc -
              (𝒜 t q)⁻¹ 1 2 * (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2) =
        (𝒜 t q i.castSucc 0 * (𝒜 t q)⁻¹ 0 j.castSucc +
          𝒜 t q i.castSucc 1 * (𝒜 t q)⁻¹ 1 j.castSucc) -
        (𝒜 t q i.castSucc 0 * (𝒜 t q)⁻¹ 0 2 +
          𝒜 t q i.castSucc 1 * (𝒜 t q)⁻¹ 1 2) *
          (𝒜 t q)⁻¹ 2 j.castSucc / (𝒜 t q)⁻¹ 2 2 := by
      ring
    rw [hexpand, hR, h2]
    field_simp [h22]
    ring
  simp only [mul_apply, one_apply, Fin.sum_univ_two, submatrix_apply, of_apply,
    Fin.castSucc_zero]
  have c1 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
  simp only [c1]
  simpa [Fin.castSucc_inj] using hgoal
end BN
