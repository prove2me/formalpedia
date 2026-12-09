-- Prove2me | solution 1 for YangMillsClassGapCore.s3_nonabelian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:35:42.878403+00:00
-- url     : https://prove2.me/submissions/cf60af1b-666e-4ac1-b9f7-cd69bb8f7452

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution : s3Mul .r .s ≠ s3Mul .s .r := by
  decide
