-- Prove2me | solution 1 for SchurMultiplierRicci.isosceles_acute_obtuse_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:04:30.279938+00:00
-- url     : https://prove2.me/submissions/98c8307f-0b6a-4321-b0d4-3edcbfa3315c

theorem solution (p q : Int) (hq : 0 < q) :
    (q + p) * (q + p) ≤ q * q + p * p ↔ p ≤ 0 := by
  have hexp : (q + p) * (q + p) = q * q + 2 * (q * p) + p * p := by grind
  rw [hexp]
  constructor
  · intro h
    have hqp : q * p ≤ 0 := by omega
    by_cases hp : p ≤ 0
    · exact hp
    · have hprod : 0 < q * p := Int.mul_pos hq (by omega)
      omega
  · intro hp
    have hqp : q * p ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hp
    omega
