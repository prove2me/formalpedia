-- Prove2me | solution 1 for P2M_BN_inv__Mat_zero_zero_4852a7e1546a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:14:49.409262+00:00
-- url     : https://prove2.me/submissions/d261fc20-319b-4010-b990-85adacb4f2e7

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_b2.hex_83.Thm_P2M_BN__Mat_zero_zero_59c9bec14ab5
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos
import Theorems.hex_06.hex_8c.Thm_P2M_BN___add_a0_ne_zero_0566909c5143


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    1 / 𝒦Mat t q γ 0 0 = γ / (a0 t q * (γ + a0 t q)) := by
  rw [𝒦Mat_zero_zero t q γ hγ]
  have ha : a0 t q ≠ 0 := (a0_pos t q hq).ne'
  have hγa : γ + a0 t q ≠ 0 := γ_add_a0_ne_zero t q γ hq hγ
  field_simp [hγ.ne', ha, hγa]
end BN
