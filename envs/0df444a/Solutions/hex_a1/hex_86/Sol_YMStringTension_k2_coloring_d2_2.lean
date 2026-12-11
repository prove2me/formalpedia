-- Prove2me | solution 2 for YMStringTension.k2_coloring_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:51:46.202723+00:00
-- url     : https://prove2.me/submissions/c220c827-b72c-4405-bdb3-8d9fecad7355

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 2 = true := by decide
