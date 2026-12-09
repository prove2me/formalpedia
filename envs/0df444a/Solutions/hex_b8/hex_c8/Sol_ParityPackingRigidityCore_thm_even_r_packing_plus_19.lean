-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_even_r_packing_plus_19
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:30:08.073716+00:00
-- url     : https://prove2.me/submissions/2dca4a8a-4c8b-41b3-8d49-c7bf57619f67

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem solution (P u w alpha N : Nat)
    (hN : N = u + w)
    (hbudget : 3 * u + alpha ≤ 3 * P + 1)
    (hw : 3 * w ≤ alpha + 55) :
    N ≤ P + 18 := by
  omega
