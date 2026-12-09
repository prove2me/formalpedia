-- Prove2me | solution 1 for BesselWronskianParity.bump_exponent_nonpos_and_unique_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:04:03.09248+00:00
-- url     : https://prove2.me/submissions/d056283a-5700-433b-bdce-5dc93adc90a1

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6
import Theorems.hex_b8.hex_4d.Thm_BesselWronskianParity_int_sq_nonneg

open BesselWronskianParity

theorem solution
    (beta R : Int) (hb : 0 < beta) (hR : 0 < R) :
    - ((beta - R) * (beta - R) * (2 * beta + R)) ≤ 0
    ∧ (- ((beta - R) * (beta - R) * (2 * beta + R)) = 0 ↔ beta = R) := by
  have hpos : 0 < 2 * beta + R := by omega
  have hsq : 0 ≤ (beta - R) * (beta - R) := int_sq_nonneg (beta - R)
  have hprod : 0 ≤ (beta - R) * (beta - R) * (2 * beta + R) :=
    Int.mul_nonneg hsq (Int.le_of_lt hpos)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hz : (beta - R) * (beta - R) * (2 * beta + R) = 0 := by omega
    rcases Int.mul_eq_zero.mp hz with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h3 <;> omega
    · omega
  · intro hbr
    subst hbr
    simp
