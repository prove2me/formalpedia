-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.plaquette_single_flip_energy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:22:40.524113+00:00
-- url     : https://prove2.me/submissions/8ef549da-ad83-4928-8d27-c025602dca86

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (gh gv : Int) :
    singlePlaquetteFlipEnergy gh gv = 4 * (gh + gv) := by
  unfold singlePlaquetteFlipEnergy
  omega
