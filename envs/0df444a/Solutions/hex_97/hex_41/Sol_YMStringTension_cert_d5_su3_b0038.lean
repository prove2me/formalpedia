-- Prove2me | solution 1 for YMStringTension.cert_d5_su3_b0038
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:52:21.2176+00:00
-- url     : https://prove2.me/submissions/1f242335-f941-4273-ab90-13ccb3e91e0f

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 5 1 6 715637 3344 = true := by decide +kernel
