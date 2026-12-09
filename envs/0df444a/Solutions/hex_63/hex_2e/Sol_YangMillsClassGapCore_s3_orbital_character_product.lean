-- Prove2me | solution 1 for YangMillsClassGapCore.s3_orbital_character_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:36:33.481565+00:00
-- url     : https://prove2.me/submissions/dcef790f-7cf1-460b-8361-b8bdcd754830

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (i : S3Irrep) (a b : S3) :
    s3Dim i * sumS3 (fun x => s3Chi i (s3Mul (s3Mul (s3Mul x a) (s3Inv x)) b))
      = 6 * s3Chi i a * s3Chi i b := by
  cases i <;> cases a <;> cases b <;> decide
