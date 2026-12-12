-- Prove2me | solution 1 for SpectralSidonCore.char2_strong_spectral_sidon_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:08:26.904009+00:00
-- url     : https://prove2.me/submissions/d381eb85-63ea-4ee4-be6d-144abd40802c

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution
    (a b : Nat) (h1 : (a + a) % 2 = 0) (h2 : (b + b) % 2 = 0) :
    (a + a) % 2 = (b + b) % 2 := by
  rw [h1, h2]
