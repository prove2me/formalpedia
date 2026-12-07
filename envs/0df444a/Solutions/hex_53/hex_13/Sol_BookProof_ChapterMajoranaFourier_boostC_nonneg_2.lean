-- Prove2me | solution 2 for BookProof.ChapterMajoranaFourier.boostC_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:04.008641+00:00
-- url     : https://prove2.me/submissions/e3a517a3-aeef-414e-adc0-83d2d7841951

-- Generated from ChapterMajoranaFourier.lean — theorem BookProof.ChapterMajoranaFourier.boostC_nonneg
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Mathlib
import Definitions.hex_a6.hex_77.Def_ChapterMajoranaFourier
open BookProof.ChapterMajoranaFourier


open Matrix


open BookProof.ChapterA3
theorem solution (m q : ℝ) : 0 ≤ boostC m q := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
