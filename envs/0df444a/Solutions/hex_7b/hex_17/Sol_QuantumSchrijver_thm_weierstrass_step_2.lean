-- Prove2me | solution 2 for QuantumSchrijver.thm_weierstrass_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:43:09.69592+00:00
-- url     : https://prove2.me/submissions/0035e99a-e4ca-464c-b7b5-e025345b1bf8

theorem solution (P U p S : Int)
    (hP : S - U ≤ P) (hp : 0 ≤ p) (hpS : p ≤ S) (hU : 0 ≤ U) :
    S * (S - (U + p)) ≤ P * (S - p) := by
  have hSp : 0 ≤ S - p := Int.sub_nonneg.mpr hpS
  have h1 : (S - U) * (S - p) ≤ P * (S - p) := Int.mul_le_mul_of_nonneg_right hP hSp
  have h2 : (S - U) * (S - p) - S * (S - (U + p)) = U * p := by
    have ha : (S - U) * (S - p) = S * S - S * p - U * S + U * p := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hb : S * (S - (U + p)) = S * S - S * U - S * p := by
      rw [Int.mul_sub, Int.mul_add]; omega
    have hc : U * S = S * U := Int.mul_comm U S
    omega
  have hUp : 0 ≤ U * p := Int.mul_nonneg hU hp
  omega
