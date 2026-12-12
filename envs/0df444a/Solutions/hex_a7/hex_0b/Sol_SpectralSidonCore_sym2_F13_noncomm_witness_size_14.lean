-- Prove2me | solution 1 for SpectralSidonCore.sym2_F13_noncomm_witness_size_14
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:10:01.142025+00:00
-- url     : https://prove2.me/submissions/b99c1623-ce2f-4573-85a7-c43f471bba22

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    allPairsDistinctSym2 13
      [(0, 12, 1), (1, 6, 3), (1, 11, 7), (3, 4, 2), (4, 0, 1), (4, 10, 3), (5, 8, 10),
       (6, 4, 2), (6, 8, 7), (7, 6, 10), (8, 8, 0), (9, 2, 4), (10, 4, 2), (12, 3, 6)] = true := by
  decide
