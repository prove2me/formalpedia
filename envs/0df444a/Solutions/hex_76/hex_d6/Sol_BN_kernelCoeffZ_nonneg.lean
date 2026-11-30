-- Prove2me | solution 1 for BN.kernelCoeffZ_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:31:48.913921+00:00
-- url     : https://prove2.me/submissions/49086228-26d3-4b11-bd4a-e8efb5a8864b

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos
import Theorems.hex_5b.hex_5b.Thm_P2M_BN___add_a0_pos_84b1b4add9fa


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    0 ≤ kernelCoeffZ t q γ :=
  one_div_nonneg.mpr
    (mul_pos (mul_pos hγ (a0_pos t q hq)) (γ_add_a0_pos t q γ hq hγ)).le
end BN
