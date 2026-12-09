-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_dvd_step3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:08:12.722757+00:00
-- url     : https://prove2.me/submissions/8de5a579-7a70-4633-a07e-8179a023900f

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q : Nat) :
    hammingT d q ∣ hammingT d q * (hammingM d q * q ^ (d - 2)) :=
  Nat.dvd_mul_right (hammingT d q) (hammingM d q * q ^ (d - 2))
