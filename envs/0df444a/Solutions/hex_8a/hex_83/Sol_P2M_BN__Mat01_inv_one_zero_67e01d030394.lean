-- Prove2me | solution 1 for P2M_BN__Mat01_inv_one_zero_67e01d030394
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:17:01.804857+00:00
-- url     : https://prove2.me/submissions/50b57099-2dfa-4d91-bc6e-7141642c155f

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_f3.hex_df.Thm_P2M_BN__Mat_one_zero_0a371f7dbcea
import Theorems.hex_2a.hex_93.Thm_P2M_BN__Mat01_det_98ad6b09144f
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143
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
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 =
      Real.sqrt 2 * m t q 1 / D2 t q := by
  have hD : D2 t q ≠ 0 := (D2_pos t q hq).ne'
  have hγa : γ + a0 t q ≠ 0 := γ_add_a0_ne_zero t q γ hq hγ
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [𝒦Mat01_det t q γ hq hγ, adjugate_fin_two]
  simp [submatrix_apply, 𝒦Mat_one_zero t q γ hγ]
  field_simp [hD, hγ.ne', hγa]
end BN
