-- Prove2me | solution 2 for YMStringTension.cert_d4_su5_b0106
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:56:52.461086+00:00
-- url     : https://prove2.me/submissions/e5d0df55-656f-4736-beb3-9c2885daf20f

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 720564 3276 = true := by decide
