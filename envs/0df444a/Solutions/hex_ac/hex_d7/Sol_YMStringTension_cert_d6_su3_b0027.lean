-- Prove2me | solution 1 for YMStringTension.cert_d6_su3_b0027
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:51:44.311439+00:00
-- url     : https://prove2.me/submissions/385e6d28-3511-4134-a1de-9efe706f4201

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 6 1 6 725871 3202 = true := by decide +kernel
