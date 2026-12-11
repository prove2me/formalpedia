-- Prove2me | solution 2 for QuantumEpidemiology.T11_containment_threshold_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:23:17.824431+00:00
-- url     : https://prove2.me/submissions/2d03f3bc-bcb9-4c73-b956-cd5405f3db62

theorem solution (bs d g gp : Int)
    (hth : gp * (d * g - bs) = d * g * (bs - g)) :
    bs * (d * g + gp) = d * g * (g + gp) := by
  rw [Int.mul_sub, Int.mul_sub] at hth
  rw [Int.mul_add, Int.mul_add]
  have c1 : bs * gp = gp * bs := Int.mul_comm bs gp
  have c2 : bs * (d * g) = d * g * bs := Int.mul_comm bs (d * g)
  have c3 : gp * (d * g) = d * g * gp := Int.mul_comm gp (d * g)
  omega
