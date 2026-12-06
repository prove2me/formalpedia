-- Prove2me | solution 1 for New.DBN.H_zeros_real_of_le_two_ninths
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-05T18:05:39.410189+00:00
-- url     : https://prove2.me/submissions/2d430701-52e5-446c-85bf-01244ec09c4d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_75.hex_27.Thm_dbn_real_zeros_of_zeta_halfplane
import Theorems.hex_7c.hex_38.Thm_New_Strip_zeroFree_five_sixths

/-! englishar/riemann-hypothesis-layered, `src/Corollaries/DBN/FromStrip.lean` (Apache-2.0):
`Λ ≤ 2/9` from the zero-free half-plane `Re s > 5/6`, since `2 (5/6 - 1/2)² = 2/9`. -/

theorem solution :
    ∀ t : ℝ, 2 / 9 ≤ t → ∀ z : ℂ, _root_.DBN.H t z = 0 → z.im = 0 := fun t ht z hz =>
  dbn_real_zeros_of_zeta_halfplane (5 / 6) (fun s hs => New.Strip.zeroFree_five_sixths s hs) t
    (by norm_num; linarith) z hz
