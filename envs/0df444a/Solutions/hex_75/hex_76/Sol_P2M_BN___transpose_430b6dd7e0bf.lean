-- Prove2me | solution 1 for P2M_BN___transpose_430b6dd7e0bf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:06:42.825164+00:00
-- url     : https://prove2.me/submissions/05e794a0-bf8a-4f88-b9bc-a61039a09794

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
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
theorem _root_.solution (hq : ∀ i, 0 < q i) : (𝒜 t q)ᵀ = 𝒜 t q := by
  have h := (𝒜_posDef t q hq).isHermitian.eq
  ext i j
  simpa [conjTranspose_apply, transpose_apply] using congr_fun₂ h i j
end BN
