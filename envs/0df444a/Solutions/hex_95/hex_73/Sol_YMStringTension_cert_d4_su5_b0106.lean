-- Prove2me | solution 1 for YMStringTension.cert_d4_su5_b0106
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:53:25.140596+00:00
-- url     : https://prove2.me/submissions/18d62552-a9bc-4046-a02b-76e86ea211a1

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 720564 3276 = true := by decide +kernel
