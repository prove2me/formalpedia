-- Prove2me | solution 1 for YMStringTension.cert_d3_su2_b002
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:53:51.76645+00:00
-- url     : https://prove2.me/submissions/efc767d1-b88d-4f68-8c45-323a9bc86e2c

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 3 1 1000 177731 17273 = true := by decide
