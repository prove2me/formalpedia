-- Prove2me | solution 1 for SpectralSidonCore.sym2_F7_noncomm_witness_size_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:09:33.31145+00:00
-- url     : https://prove2.me/submissions/d6fcb4b1-12ed-4a37-9d2e-e865369642d6

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    allPairsDistinctSym2 7
      [(0, 4, 1), (2, 3, 2), (3, 0, 5), (3, 2, 4), (4, 4, 0), (4, 5, 0), (5, 0, 2), (6, 0, 4)] = true := by
  decide
