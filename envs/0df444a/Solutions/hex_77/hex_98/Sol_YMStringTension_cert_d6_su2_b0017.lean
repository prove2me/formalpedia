-- Prove2me | solution 1 for YMStringTension.cert_d6_su2_b0017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:52:04.641298+00:00
-- url     : https://prove2.me/submissions/b05e1310-654c-4246-af56-a2872a6b5035

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 6 1 6 694149 3649 = true := by decide +kernel
