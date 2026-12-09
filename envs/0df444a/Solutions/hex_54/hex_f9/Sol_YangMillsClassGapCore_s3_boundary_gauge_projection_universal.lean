-- Prove2me | solution 1 for YangMillsClassGapCore.s3_boundary_gauge_projection_universal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T20:57:44.910218+00:00
-- url     : https://prove2.me/submissions/d2841765-1183-409c-9e37-58a67d2e0d5d

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore
theorem solution (t : Nat) (g h : S3) :
    sumS3 (fun x => s3Kernel t (annularWord s3Group g h x))
      = 6 * s3ClassTransfer t g h := by
  cases g <;> cases h <;> simp only [sumS3, annularWord, s3Group, s3Mul, s3Inv, s3Kernel, s3ClassTransfer, s3Chi] <;> grind
