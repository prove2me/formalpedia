-- Prove2me | solution 1 for QuantumSchrijver.thm_comonotonic_density_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:43:26.328283+00:00
-- url     : https://prove2.me/submissions/cc331adb-f9c1-4fd9-aff4-e166ede92875

theorem solution (a b S : Int) :
    a * (S - a) - b * (S - b) = (a - b) * (S - a - b) := by
  have h7 : b * a = a * b := Int.mul_comm b a
  simp only [Int.mul_sub, Int.sub_mul, h7]
  omega
