-- Prove2me | solution 2 for NevoPeevaHallEngine.nevo_peeva_regularity_consequences
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:00:47.71606+00:00
-- url     : https://prove2.me/submissions/692a412f-7b87-46b9-af11-c1b6ca9f274b

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution (R q : Nat) (hR : 2 ≤ R) (hq : 1 ≤ q) :
    regPow R q ≤ 2 * q + R - 2 ∧
    (regPow R q = 2 * q + R - 2 ↔ q = 1 ∨ R = 2) ∧
    (q ≤ R - 2 → regPow R (q + 1) = regPow R q + 1) ∧
    (R - 1 ≤ q → regPow R (q + 1) = regPow R q + 2) ∧
    (regPow R 2 = 4 ↔ R ≤ 3) := by
  unfold regPow
  refine ⟨by omega, ?_, fun h => by omega, fun h => by omega, ?_⟩
  · constructor
    · intro h
      if hq1 : q = 1 then exact Or.inl hq1
      else exact Or.inr (by omega)
    · intro h
      rcases h with h1 | h2 <;> omega
  · constructor
    · intro h; omega
    · intro h; omega
