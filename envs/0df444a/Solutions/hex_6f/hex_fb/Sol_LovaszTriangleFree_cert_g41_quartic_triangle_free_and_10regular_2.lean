-- Prove2me | solution 2 for LovaszTriangleFree.cert_g41_quartic_triangle_free_and_10regular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:47:41.62647+00:00
-- url     : https://prove2.me/submissions/480891b2-9ebd-4865-8dba-0f9fbf78bb8d

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkCirculantTF 41 10 H4_41 = true := by
  decide
