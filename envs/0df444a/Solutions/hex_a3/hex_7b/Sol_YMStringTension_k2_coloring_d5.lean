-- Prove2me | solution 1 for YMStringTension.k2_coloring_d5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:52:21.053611+00:00
-- url     : https://prove2.me/submissions/50815334-3480-418a-95e8-ee3f982c6af3

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 5 = true := by decide
