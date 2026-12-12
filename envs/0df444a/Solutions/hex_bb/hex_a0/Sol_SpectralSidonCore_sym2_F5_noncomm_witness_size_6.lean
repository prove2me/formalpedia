-- Prove2me | solution 1 for SpectralSidonCore.sym2_F5_noncomm_witness_size_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:09:22.098429+00:00
-- url     : https://prove2.me/submissions/3f719214-5ebe-4b5a-b86b-01399e060851

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    allPairsDistinctSym2 5
      [(0, 1, 1), (0, 3, 0), (1, 2, 1), (2, 0, 0), (3, 2, 4), (4, 1, 4)] = true := by
  decide
