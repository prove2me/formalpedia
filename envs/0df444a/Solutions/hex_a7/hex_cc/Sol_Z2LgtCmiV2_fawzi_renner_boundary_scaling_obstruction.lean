-- Prove2me | solution 1 for Z2LgtCmiV2.fawzi_renner_boundary_scaling_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:08:33.560024+00:00
-- url     : https://prove2.me/submissions/3b8aff32-f719-46b5-9a97-a29269a80b04

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution :
    ∃ sigB kDecay boundI negLogF2 : Int,
      sigB > 1 ∧ boundI ≤ sigB * kDecay ∧ negLogF2 ≤ boundI ∧ negLogF2 > kDecay := by
  exact ⟨3, 2, 5, 5, by omega, by omega, by omega, by omega⟩
