-- Prove2me | solution 2 for P2M_BN_inv___two_two_f1bdba7b7460
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:13:32.691134+00:00
-- url     : https://prove2.me/submissions/6b444363-d200-4866-a42e-fbec54cb2a28

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_21.hex_ce.Thm_P2M_BN___00_6cb26900b0d2
import Theorems.hex_fa.hex_77.Thm_P2M_BN___01_2071474d586f
import Theorems.hex_16.hex_b6.Thm_P2M_BN___10_31fa46cf0d1f
import Theorems.hex_74.hex_ef.Thm_P2M_BN___11_651df7ec79ef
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
    (𝒜 t q)⁻¹ 2 2 = D2 t q / Δ t q := by
  have hΔ : Δ t q ≠ 0 := (Δ_pos t q hq).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Δ]
  have hadj : (𝒜 t q).adjugate 2 2 = D2 t q := by
    rw [adjugate_fin_three]
    simp [𝒜_00, 𝒜_11, 𝒜_01, 𝒜_10, D2]
    ring_nf
    rw [hsq]
    ring
  rw [hadj]
  field_simp [hΔ]
end BN
