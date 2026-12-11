-- Prove2me | solution 1 for YoungMultichainReciprocity.staircase_shift_strict_iff_weak
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:47:21.63539+00:00
-- url     : https://prove2.me/submissions/dc49aec9-c49c-48a5-8f0d-3f938e861fbf

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (m k : Nat)
    (pi : Nat → Nat → Nat) :
    (∀ i j, i < m → j + 1 < k →
      (pi i (j + 1) + staircaseShift m k i (j + 1) < pi i j + staircaseShift m k i j ↔
       pi i (j + 1) ≤ pi i j)) ∧
    (∀ i j, i + 1 < m → j < k →
      (pi (i + 1) j + staircaseShift m k (i + 1) j < pi i j + staircaseShift m k i j ↔
       pi (i + 1) j ≤ pi i j)) ∧
    (1 ≤ pi (m - 1) (k - 1) + staircaseShift m k (m - 1) (k - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j _ hj
    unfold staircaseShift
    constructor <;> intro h <;> omega
  · intro i j hi _
    unfold staircaseShift
    constructor <;> intro h <;> omega
  · unfold staircaseShift
    omega
