-- Prove2me | solution 1 for GlobalTheory.ZetaProd.zeta_three_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:25.060591+00:00
-- url     : https://prove2.me/submissions/0795f215-6623-4d0c-9bad-1a6acccfdeb5

import Mathlib
import Definitions.hex_b0.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZetaProdSphereVolumeBounds
import Theorems.hex_f6.hex_08.Thm_GlobalTheory_ZetaProd_zeta_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Real
open GlobalTheory
open GlobalTheory.ZetaProd
namespace GlobalTheory.ZetaProd
theorem _root_.solution : (∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3) ≤ 1.2027 :=
  (zeta_le 1 30 (by norm_num)).trans (by norm_num [Finset.sum_range_succ])
end GlobalTheory.ZetaProd
