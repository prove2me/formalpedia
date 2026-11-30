-- Prove2me | solution 1 for BookProof.ChapterMajoranaFourier.boostS_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:39:24.892184+00:00
-- url     : https://prove2.me/submissions/4a9e10f1-9dbc-45ba-a4de-364a0e0c2572

-- Generated from ChapterMajoranaFourier.lean — solution of BookProof.ChapterMajoranaFourier.boostS_nonneg
import Mathlib
import Definitions.hex_a6.hex_77.Def_ChapterMajoranaFourier
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterMajoranaFourier



open Matrix


open BookProof.ChapterA3

set_option maxHeartbeats 1000000 in
theorem solution (m q : ℝ) : 0 ≤ boostS m q := Real.sqrt_nonneg _
