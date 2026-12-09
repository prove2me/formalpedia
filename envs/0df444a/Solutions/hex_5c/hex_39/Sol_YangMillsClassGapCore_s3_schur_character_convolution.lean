-- Prove2me | solution 1 for YangMillsClassGapCore.s3_schur_character_convolution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:36:49.990288+00:00
-- url     : https://prove2.me/submissions/d666e4ce-c901-461f-9be2-0ac85815d28b

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (i j : S3Irrep) (A B : S3) :
    s3Dim i * sumS3 (fun u => s3Chi i (s3Mul A u) * s3Chi j (s3Mul (s3Inv u) B))
      = if i = j then 6 * s3Chi i (s3Mul A B) else 0 := by
  cases i <;> cases j <;> cases A <;> cases B <;> decide
