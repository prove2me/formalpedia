-- Prove2me | solution 2 for YMStringTension.cert_d4_su6_b0127
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:57:20.865129+00:00
-- url     : https://prove2.me/submissions/d909f648-3ead-43a4-a95d-fc2ed89caed5

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 719368 3292 = true := by decide
