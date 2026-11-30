-- Prove2me | solution 1 for BN.kernelCoeffP_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:31:18.348664+00:00
-- url     : https://prove2.me/submissions/9ce497c3-f53e-42ba-9985-bb4ec0103336

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : 0 ≤ kernelCoeffP t q :=
  div_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (mul_pos (a0_pos t q hq) (D2_pos t q hq)).le
end BN
