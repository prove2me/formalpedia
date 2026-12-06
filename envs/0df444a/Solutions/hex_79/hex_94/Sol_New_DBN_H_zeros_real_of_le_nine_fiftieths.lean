-- Prove2me | solution 1 for New.DBN.H_zeros_real_of_le_nine_fiftieths
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-05T18:04:22.796496+00:00
-- url     : https://prove2.me/submissions/7a8849bd-fa0e-4b31-bc3d-8a83e6255a76
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_75.hex_27.Thm_dbn_real_zeros_of_zeta_halfplane
import Theorems.hex_87.hex_38.Thm_New_Strip_zeroFree_four_fifths

/-! englishar/riemann-hypothesis-layered, `src/Corollaries/DBN/FromStrip.lean` (Apache-2.0):
`Λ ≤ 9/50` from the zero-free half-plane `Re s > 4/5`, since `2 (4/5 - 1/2)² = 9/50`. -/

theorem solution :
    ∀ t : ℝ, 9 / 50 ≤ t → ∀ z : ℂ, _root_.DBN.H t z = 0 → z.im = 0 := fun t ht z hz =>
  dbn_real_zeros_of_zeta_halfplane (4 / 5) (fun s hs => New.Strip.zeroFree_four_fifths s hs) t
    (by norm_num; linarith) z hz
