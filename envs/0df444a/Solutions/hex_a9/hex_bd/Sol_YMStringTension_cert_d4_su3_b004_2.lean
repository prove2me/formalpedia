-- Prove2me | solution 2 for YMStringTension.cert_d4_su3_b004
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:55:56.24352+00:00
-- url     : https://prove2.me/submissions/536590c6-2198-4238-b290-cd4b5cdfdb74

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 50 399244 9180 = true := by decide
