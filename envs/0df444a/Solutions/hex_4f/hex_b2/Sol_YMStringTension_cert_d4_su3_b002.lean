-- Prove2me | solution 1 for YMStringTension.cert_d4_su3_b002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:55:03.877999+00:00
-- url     : https://prove2.me/submissions/784e1a25-906e-4bd4-9dd6-1a7d54a8f944

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 1000 194850 16354 = true := by decide
