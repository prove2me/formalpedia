-- Prove2me | solution 1 for SpectralSidonCore.sym3_F3_noncomm_witness_size_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:10:17.85067+00:00
-- url     : https://prove2.me/submissions/c5adea59-da49-49c6-988f-e70ef56b4274

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    allPairsDistinctSym3 3
      [[0, 0, 0, 2, 2, 1], [0, 0, 1, 0, 0, 0], [0, 2, 1, 0, 0, 2],
       [1, 0, 0, 2, 0, 2], [2, 2, 0, 0, 0, 0], [2, 2, 0, 0, 1, 2]] = true := by
  decide
