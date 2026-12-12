-- Prove2me | solution 1 for LovaszTriangleFree.cert_g41_quotient_matrix_and_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:44:48.919833+00:00
-- url     : https://prove2.me/submissions/35a37590-8924-4d60-99a7-3d5ec8f95522

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution : checkG41EquitableAndMinPoly = true := by decide +kernel
