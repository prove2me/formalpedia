-- Prove2me | solution 1 for BN.leading2_inv_bilinear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:23:46.448443+00:00
-- url     : https://prove2.me/submissions/d8ddc061-a434-41ac-b1b6-24e2162a7509

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_3b.hex_f2.Thm_P2M_BN_leading2___inv_one_one_e143b58a7fec
import Theorems.hex_02.hex_ee.Thm_P2M_BN_leading2___inv_one_zero_31f52fe8e399
import Theorems.hex_2d.hex_41.Thm_BN_D2_eq_det_leading
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_74.hex_ef.Thm_P2M_BN___11_651df7ec79ef
import Theorems.hex_f8.hex_12.Thm_P2M_BN___posDef_f3830e1e55b4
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
theorem _root_.solution (hq : ∀ i, 0 < q i) (z0 z1 w0 w1 : ℝ) :
    z0 * w0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 0 +
      z0 * w1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 1 +
      z1 * w0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 +
      z1 * w1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 =
      (a0 t q * z1 + Real.sqrt 2 * m t q 1 * z0) *
          (a0 t q * w1 + Real.sqrt 2 * m t q 1 * w0) / (a0 t q * D2 t q) +
        z0 * w0 / a0 t q := by
  have hD : D2 t q ≠ 0 := (D2_pos t q hq).ne'
  have ha : a0 t q ≠ 0 := (a0_pos t q hq).ne'
  have h11 := leading2_𝒜_inv_one_one t q hq
  have h10 := leading2_𝒜_inv_one_zero t q hq
  have h01 : ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 1 =
      Real.sqrt 2 * m t q 1 / D2 t q := by
    have hH : (((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹).IsHermitian :=
      ((𝒜_posDef t q hq).submatrix (Fin.castSucc_injective 2)).isHermitian.inv
    have hsym := hH.apply 0 1
    simp only [star_trivial] at hsym
    rw [← hsym, h10]
  have h00 : ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 0 =
      (1 + 2 * m t q 2) / D2 t q := by
    rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    rw [← D2_eq_det_leading, adjugate_fin_two]
    simp [submatrix_apply, 𝒜_11]
    field_simp [hD]
  rw [h00, h01, h10, h11]
  field_simp [hD, ha]
  ring_nf
  simp [D2]
  ring
end BN
