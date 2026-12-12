-- Prove2me | solution 1 for LovaszTriangleFree.cert_g17_quartic_triangle_free_and_4regular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:43:06.17934+00:00
-- url     : https://prove2.me/submissions/02a1b554-62d8-459b-93a3-38a7eaa9c282

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkCirculantTF 17 4 H4_17 = true := by decide +kernel