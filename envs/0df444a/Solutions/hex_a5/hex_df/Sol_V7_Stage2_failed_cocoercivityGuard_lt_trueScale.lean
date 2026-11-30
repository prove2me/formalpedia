-- Prove2me | solution 1 for V7.Stage2.failed_cocoercivityGuard_lt_trueScale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:24:49.123258+00:00
-- url     : https://prove2.me/submissions/6c7ee002-d7a2-4a76-9016-0036ad84371e

import Definitions.hex_76.hex_d8.Def_V7_Proofs_Stage1E03
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Theorems.hex_1a.hex_50.Thm_V7_Stage2_cocoercivityGuard_of_scale_ge

set_option autoImplicit true
open V7
open V7.Stage2
namespace V7.Stage2
theorem _root_.solution {p L M : ℝ} (hp : 1 < p)
    (inst : PositiveInstance p d x0) (hL : inst.L = L)
    (x y : Point d) (hfail : ¬ CocoercivityGuard p M inst.oracle x y) :
    M < L := by
  by_contra hnot
  exact hfail (cocoercivityGuard_of_scale_ge hp inst
    (le_of_not_gt hnot) hL x y)
end V7.Stage2
