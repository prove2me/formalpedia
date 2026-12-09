-- Prove2me | solution 1 for MatrixFormsSNFCore.t03_bil3_2_2_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:25:08.40312+00:00
-- url     : https://prove2.me/submissions/68d08d64-b15d-4979-ad72-dcff41f6a8ac

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution : 32 + 17 + 31 + 1 = bilOrder 3 2 ∧ bilDeg 3 2 = 32 := by decide
