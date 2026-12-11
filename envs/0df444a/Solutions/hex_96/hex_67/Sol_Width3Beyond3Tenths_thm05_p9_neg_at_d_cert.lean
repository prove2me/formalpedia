-- Prove2me | solution 1 for Width3Beyond3Tenths.thm05_p9_neg_at_d_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:25:19.587181+00:00
-- url     : https://prove2.me/submissions/8b9e7c31-c6dc-487e-8e57-fdaeddeff1c0

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem solution : p9Hom 15221 50000 < 0 := by decide
