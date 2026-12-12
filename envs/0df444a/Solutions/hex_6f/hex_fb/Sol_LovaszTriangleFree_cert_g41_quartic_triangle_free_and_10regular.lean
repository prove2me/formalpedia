-- Prove2me | solution 1 for LovaszTriangleFree.cert_g41_quartic_triangle_free_and_10regular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:44:52.792528+00:00
-- url     : https://prove2.me/submissions/599de27f-1649-4cd5-a315-a09c7af615a7

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution : checkCirculantTF 41 10 H4_41 = true := by decide +kernel
