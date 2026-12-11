-- Prove2me | solution 2 for YMStringTension.cert_d6_su3_b0027
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:58:17.443861+00:00
-- url     : https://prove2.me/submissions/75d54896-c1c6-4868-b104-bb4ee8a86605

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 6 1 6 725871 3202 = true := by decide
