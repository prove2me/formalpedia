-- Prove2me | solution 1 for KMeansTaper.theorem_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:48:55.416149+00:00
-- url     : https://prove2.me/submissions/4114537d-f2ea-4f55-bd8c-2670b90f0dd5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_df.hex_a0.Thm_KMeansTaper_theorem_C_2
import Theorems.hex_90.hex_4a.Thm_KMeansTaper_certC_kappa8

section
namespace KMeansTaper

theorem chk_theorem_3_2 : SFI 8 (c085 : ℝ) :=
  theorem_C_2 8 (c085 : ℝ) 2 6 (3 / 8) (9 / 16) 2 le_rfl (by unfold c085; norm_num)
    (by unfold c085; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    certC_kappa8

end KMeansTaper
end

theorem solution : type_of% @KMeansTaper.chk_theorem_3_2 := @KMeansTaper.chk_theorem_3_2
