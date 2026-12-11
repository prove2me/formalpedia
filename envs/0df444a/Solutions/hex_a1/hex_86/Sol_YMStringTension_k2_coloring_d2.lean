-- Prove2me | solution 1 for YMStringTension.k2_coloring_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:50:37.236096+00:00
-- url     : https://prove2.me/submissions/3af30d99-116c-4e6c-a8c6-26694c4c5cb0

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 2 = true := by decide
