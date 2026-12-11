-- Prove2me | solution 2 for QuantumEpidemiology.T16_lorentzian_destructive_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:24:31.36519+00:00
-- url     : https://prove2.me/submissions/9981d72e-7c11-439b-b0e7-042223c8e57b

theorem solution (bs g wsq : Int)
    (hth : wsq * (bs - 2 * g) = 2 * g * g * g) :
    bs * wsq = 2 * g * (g * g + wsq) := by
  rw [Int.mul_sub] at hth
  rw [Int.mul_add]
  have c1 : wsq * bs = bs * wsq := Int.mul_comm wsq bs
  have c2 : wsq * (2 * g) = 2 * g * wsq := Int.mul_comm wsq (2 * g)
  have c3 : 2 * g * (g * g) = 2 * g * g * g := by rw [← Int.mul_assoc]
  omega
