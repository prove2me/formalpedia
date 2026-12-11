-- Prove2me | solution 2 for QuantumEpidemiology.T13_antizeno_threshold_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:23:51.752567+00:00
-- url     : https://prove2.me/submissions/d149354c-cf78-45a6-93f5-ecf8931ac0ba

theorem solution (bs d g gp : Int)
    (hth : gp * (bs - d * g) = d * g * g) :
    bs * gp = d * g * (g + gp) := by
  rw [Int.mul_sub] at hth
  rw [Int.mul_add]
  have c1 : gp * bs = bs * gp := Int.mul_comm gp bs
  have c2 : gp * (d * g) = d * g * gp := Int.mul_comm gp (d * g)
  omega
