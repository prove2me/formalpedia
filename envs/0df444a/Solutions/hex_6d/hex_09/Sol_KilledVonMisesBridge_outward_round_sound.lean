-- Prove2me | solution 1 for KilledVonMisesBridge.outward_round_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:10:48.594426+00:00
-- url     : https://prove2.me/submissions/a558804b-9b45-46e4-b4c2-cebf2a4b0097

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (a D : Int) (hD : 0 < D) :
    (Int.ediv a D) * D ≤ a ∧ a ≤ (-(Int.ediv (-a) D)) * D := by
  have h1 : D * Int.ediv a D + Int.emod a D = a := Int.mul_ediv_add_emod a D
  have hr1 : 0 ≤ Int.emod a D := Int.emod_nonneg a (by omega)
  have h2 : D * Int.ediv (-a) D + Int.emod (-a) D = -a := Int.mul_ediv_add_emod (-a) D
  have hr2 : 0 ≤ Int.emod (-a) D := Int.emod_nonneg (-a) (by omega)
  have hc1 : Int.ediv a D * D = D * Int.ediv a D := Int.mul_comm _ _
  have hc2 : (-(Int.ediv (-a) D)) * D = -(D * Int.ediv (-a) D) := by
    rw [Int.neg_mul, Int.mul_comm]
  constructor
  · omega
  · omega
