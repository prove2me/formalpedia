-- Prove2me | solution 2 for BookProof.ChapterMajoranaFourier.boostS_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:03.885504+00:00
-- url     : https://prove2.me/submissions/9d93b147-c9d4-4fb1-9582-e193f5753e24

-- Generated from ChapterMajoranaFourier.lean — theorem BookProof.ChapterMajoranaFourier.boostS_nonneg
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Mathlib
import Definitions.hex_a6.hex_77.Def_ChapterMajoranaFourier
open BookProof.ChapterMajoranaFourier


open Matrix


open BookProof.ChapterA3
theorem solution (m q : ℝ) : 0 ≤ boostS m q := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
