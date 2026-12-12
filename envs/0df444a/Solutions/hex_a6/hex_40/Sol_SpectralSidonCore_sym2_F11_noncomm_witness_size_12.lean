-- Prove2me | solution 1 for SpectralSidonCore.sym2_F11_noncomm_witness_size_12
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:09:44.553216+00:00
-- url     : https://prove2.me/submissions/d4a75334-e094-4e06-9537-01f14926e2f5

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    allPairsDistinctSym2 11
      [(0, 0, 2), (0, 0, 10), (1, 7, 8), (2, 9, 8), (3, 0, 0), (4, 1, 0),
       (6, 6, 0), (6, 10, 2), (7, 4, 6), (8, 3, 3), (9, 6, 7), (10, 3, 2)] = true := by
  decide
