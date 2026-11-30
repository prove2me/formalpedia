-- Prove2me | solution 1 for BookProof.ChapterF7.position_l2Symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:07:47.575494+00:00
-- url     : https://prove2.me/submissions/115f33ff-1a2e-4272-91d7-941a212c9305

-- Generated from ChapterF7.lean — solution of BookProof.ChapterF7.position_l2Symmetric
import Mathlib
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Theorems.hex_1f.hex_06.Thm_BookProof_ChapterF7_mulOp_l2Symmetric
open BookProof.ChapterF7



open SchwartzMap MeasureTheory Complex
open scoped BigOperators


noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution : IsL2Symmetric position := mulOp_l2Symmetric _ _
