-- Prove2me | solution 1 for F139HammingRookBoxSNF.box3_arrowhead_phi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:35:56.382378+00:00
-- url     : https://prove2.me/submissions/9dc37073-b242-4b98-8777-69a082260e95

theorem solution (a b c : Int) :
    (a - 1) * (b * c) + (b - 1) * (a * c) + (c - 1) * (a * b)
    = 3 * (a * b * c) - a * b - a * c - b * c := by
  have h1 : (a - 1) * (b * c) = a * b * c - b * c := by
    rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc]
  have h2 : (b - 1) * (a * c) = a * b * c - a * c := by
    rw [Int.sub_mul, Int.one_mul, ← Int.mul_assoc b a c, Int.mul_comm b a]
  have h3 : (c - 1) * (a * b) = a * b * c - a * b := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm c (a * b)]
  omega
