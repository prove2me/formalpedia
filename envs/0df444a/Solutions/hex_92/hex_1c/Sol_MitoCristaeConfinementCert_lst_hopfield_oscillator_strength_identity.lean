-- Prove2me | solution 1 for MitoCristaeConfinementCert.lst_hopfield_oscillator_strength_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:36:11.961758+00:00
-- url     : https://prove2.me/submissions/58f5c42c-f067-4282-922c-b9379733a0ac

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (wLO2 w02 g2 f_num f_den : Int)
    (hHop : wLO2 = w02 + 4 * g2)
    (hOsc : f_num * w02 = f_den * (4 * g2)) :
    f_den * wLO2 = (f_den + f_num) * w02 := by
  rw [hHop, Int.mul_add, Int.add_mul, ← hOsc]
