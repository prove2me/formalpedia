-- Prove2me | solution 1 for YMStringTension.cert_d4_su3_b005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:55:21.624845+00:00
-- url     : https://prove2.me/submissions/900f0a70-f8a4-4f0f-8118-3f4b5a1fbeb6

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 20 515597 6623 = true := by decide
