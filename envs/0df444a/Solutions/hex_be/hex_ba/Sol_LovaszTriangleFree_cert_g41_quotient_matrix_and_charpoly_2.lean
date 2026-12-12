-- Prove2me | solution 2 for LovaszTriangleFree.cert_g41_quotient_matrix_and_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:47:58.258257+00:00
-- url     : https://prove2.me/submissions/026e4ff6-5565-45cb-bf48-7f9972b5721d

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkG41EquitableAndMinPoly = true := by
  decide
