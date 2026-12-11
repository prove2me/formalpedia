-- Prove2me | solution 1 for YMStringTension.cert_d4_su6_b0127
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:52:53.393466+00:00
-- url     : https://prove2.me/submissions/629889d1-641d-4c65-b250-95d4d62fd34e

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 719368 3292 = true := by decide +kernel
