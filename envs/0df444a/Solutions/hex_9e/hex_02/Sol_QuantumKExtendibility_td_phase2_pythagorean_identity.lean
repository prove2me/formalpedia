-- Prove2me | solution 1 for QuantumKExtendibility.td_phase2_pythagorean_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:33:06.721148+00:00
-- url     : https://prove2.me/submissions/30cb510a-6f05-4a01-9824-1622d45fd779

import Mathlib.Tactic

theorem solution (k P D : Int) :
    (2 * k * P - (2 * k - 1) * D) * (2 * k * P - (2 * k - 1) * D) + 4 * (k * k) * (P * (D - P)) =
      D * D + 4 * k * (k - 1) * (D * (D - P)) := by ring
