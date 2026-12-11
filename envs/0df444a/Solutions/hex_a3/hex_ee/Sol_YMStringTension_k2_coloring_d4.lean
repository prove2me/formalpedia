-- Prove2me | solution 1 for YMStringTension.k2_coloring_d4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:52:09.38235+00:00
-- url     : https://prove2.me/submissions/843550fb-6998-4f27-a69c-72c8bfaf2f29

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 4 = true := by decide
