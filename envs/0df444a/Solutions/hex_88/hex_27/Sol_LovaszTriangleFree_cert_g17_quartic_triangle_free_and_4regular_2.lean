-- Prove2me | solution 2 for LovaszTriangleFree.cert_g17_quartic_triangle_free_and_4regular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:47:24.997646+00:00
-- url     : https://prove2.me/submissions/f802a396-0cd6-4663-83e7-ff8028c8bffe

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkCirculantTF 17 4 H4_17 = true := by
  decide
