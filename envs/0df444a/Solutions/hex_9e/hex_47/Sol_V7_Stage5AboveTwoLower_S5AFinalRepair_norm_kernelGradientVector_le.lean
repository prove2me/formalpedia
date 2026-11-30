-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AFinalRepair.norm_kernelGradientVector_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:32.745241+00:00
-- url     : https://prove2.me/submissions/0724f6f0-9313-403a-bb98-4547204c6433

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Theorems.hex_47.hex_b2.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_le_lpNorm
import Theorems.hex_2c.hex_78.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_kernelGradientVector
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent


set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AFinalRepair
theorem _root_.solution {r theta : ℝ} (hr : 2 < r)
    (htheta : 1 < theta) {d : ℕ} (x : Point d) :
    ‖kernelGradientVector r theta x‖ ≤
      4 * theta * O3.lpNorm r x ^ (2 * theta - 1) := by
  have hq : 1 ≤ O3.conjugateExponent r :=
    (O3.one_lt_conjugateExponent (by linarith : 1 < r)).le
  exact (norm_le_lpNorm hq _).trans_eq
    (lpNorm_kernelGradientVector hr htheta x)
end V7.Stage5AboveTwoLower.S5AFinalRepair
