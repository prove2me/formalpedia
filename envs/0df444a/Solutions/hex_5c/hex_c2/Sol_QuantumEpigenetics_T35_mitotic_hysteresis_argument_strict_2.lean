-- Prove2me | solution 2 for QuantumEpigenetics.T35_mitotic_hysteresis_argument_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:07:35.767173+00:00
-- url     : https://prove2.me/submissions/7dc09ac4-7085-4855-934a-6d5a29be69db

theorem solution (d q : Int) (hd : 3 ≤ d) (hq : 0 < q) :
    d * (1 - q) + q < d - q := by
  rw [Int.mul_sub, Int.mul_one]
  have h1 : 2 * q < d * q := by
    have : (d - 2) * q > 0 := Int.mul_pos (by omega) hq
    rw [Int.sub_mul] at this
    omega
  omega
