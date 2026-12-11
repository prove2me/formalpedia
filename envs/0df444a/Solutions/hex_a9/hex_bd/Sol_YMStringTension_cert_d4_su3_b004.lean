-- Prove2me | solution 1 for YMStringTension.cert_d4_su3_b004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:55:38.753754+00:00
-- url     : https://prove2.me/submissions/42bee1ed-0c36-4363-a393-727dfe8d2d5c

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 50 399244 9180 = true := by decide
