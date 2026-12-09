-- Prove2me | solution 1 for YangMillsClassGapCore.sumS3_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:37:48.165193+00:00
-- url     : https://prove2.me/submissions/2a8a5850-0af0-4a4d-8998-f82b8aad2075

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (c : Int) (f : S3 → Int) :
    sumS3 (fun u => c * f u) = c * sumS3 f := by
  unfold sumS3
  dsimp only
  simp only [Int.mul_add]
