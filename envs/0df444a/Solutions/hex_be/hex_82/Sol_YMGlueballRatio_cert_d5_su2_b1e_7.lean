-- Prove2me | solution 1 for YMGlueballRatio.cert_d5_su2_b1e_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:27:50.256068+00:00
-- url     : https://prove2.me/submissions/d70fd080-857a-4c47-ada6-87bbb7b77abf

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution : ratioCertValid 12712 17505 48918 70018 2794 5509 1169 1964 = true := by decide +kernel
