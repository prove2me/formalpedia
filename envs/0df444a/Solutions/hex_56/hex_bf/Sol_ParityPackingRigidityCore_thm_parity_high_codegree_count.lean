-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_parity_high_codegree_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:28:43.955967+00:00
-- url     : https://prove2.me/submissions/29410235-d7e5-4f0c-bb4f-fa2239488874

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem solution (M q1 q3 t alpha : Nat)
    (hpart : q1 + q3 = M)
    (hsum : q1 + 3 * q3 ≤ M + t * alpha) :
    2 * q3 ≤ t * alpha := by
  omega
