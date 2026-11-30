-- Prove2me | solution 1 for BookProof.ChapterMajoranaFourier.boostC_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:39:21.241295+00:00
-- url     : https://prove2.me/submissions/351ec21e-96fc-4823-a0c6-91c797dd8351

-- Generated from ChapterMajoranaFourier.lean — solution of BookProof.ChapterMajoranaFourier.boostC_nonneg
import Mathlib
import Definitions.hex_a6.hex_77.Def_ChapterMajoranaFourier
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterMajoranaFourier



open Matrix


open BookProof.ChapterA3

set_option maxHeartbeats 1000000 in
theorem solution (m q : ℝ) : 0 ≤ boostC m q := Real.sqrt_nonneg _
