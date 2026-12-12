-- Prove2me | solution 1 for SubtractionSolitonCore.phase1_to_phase2_catastrophic_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:56:23.34297+00:00
-- url     : https://prove2.me/submissions/da20fae2-8edb-4df0-8f25-97cc88e62375

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k : Int) (hk : 3 ≤ k) :
    let b := 2 * k
    let c2 := (k + 1) * (2 * k - 1) - 1
    b + c2 = (k + 2) * (2 * k - 1) ∧
    (k * k - 2) * (2 * k - 1) < phase1PreperiodP k 0 k := by
  dsimp only [phase1PreperiodP]
  constructor
  · rw [Int.add_mul, Int.add_mul, Int.one_mul]; omega
  · have h0 : (k - 1) * 0 * (4 * k * k - 1) = 0 := by simp
    rw [h0, Int.zero_add]; omega
