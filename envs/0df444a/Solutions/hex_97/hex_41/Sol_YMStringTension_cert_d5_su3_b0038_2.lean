-- Prove2me | solution 2 for YMStringTension.cert_d5_su3_b0038
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:57:49.244153+00:00
-- url     : https://prove2.me/submissions/7b4c8ad3-382d-4107-b1f5-6ce3f3c65486

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 5 1 6 715637 3344 = true := by decide
