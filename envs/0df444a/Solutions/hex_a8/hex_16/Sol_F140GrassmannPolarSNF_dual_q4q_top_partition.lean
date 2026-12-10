-- Prove2me | solution 1 for F140GrassmannPolarSNF.dual_q4q_top_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:38:06.989151+00:00
-- url     : https://prove2.me/submissions/781336c9-247c-4872-a60f-be9dfdfa21b9

import Mathlib.Tactic

theorem solution (q : Int) :
    q * (q - 1) * (q - 1) + 2 * (q * q - 1) = q * (q * q + 1) - 2 := by
  ring
