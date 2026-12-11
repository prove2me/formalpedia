-- Prove2me | solution 1 for YMStringTension.cert_d4_su2_b0015
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:55:11.352173+00:00
-- url     : https://prove2.me/submissions/c04567be-1fdd-48da-a2d6-914e0957fd0a

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 1000 253412 13726 = true := by decide
