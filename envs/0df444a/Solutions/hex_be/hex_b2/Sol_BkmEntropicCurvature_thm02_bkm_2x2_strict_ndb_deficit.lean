-- Prove2me | solution 1 for BkmEntropicCurvature.thm02_bkm_2x2_strict_ndb_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:17:42.262929+00:00
-- url     : https://prove2.me/submissions/3709d9fe-c427-4f1c-bbb5-12d7cb8e3fba

theorem solution (h1 h2 w : Int) (hh2 : h2 > h1) (hw : w ≠ 0) :
    (h2 - h1) * (h2 - h1) * (h1 * h2 + w * w) > (h2 - h1) * (h2 - h1) * (h1 * h2) := by
  have hd : h2 - h1 > 0 := by omega
  have hd2 : (h2 - h1) * (h2 - h1) > 0 := Int.mul_pos hd hd
  have hw2 : w * w > 0 := by
    by_cases h : w > 0
    · exact Int.mul_pos h h
    · have hn : -w > 0 := by omega
      have hp : (-w) * (-w) > 0 := Int.mul_pos hn hn
      have heq : (-w) * (-w) = w * w := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [heq] at hp
      exact hp
  have hprod : (h2 - h1) * (h2 - h1) * (w * w) > 0 := Int.mul_pos hd2 hw2
  have hlin : (h2 - h1) * (h2 - h1) * (h1 * h2 + w * w) =
      (h2 - h1) * (h2 - h1) * (h1 * h2) + (h2 - h1) * (h2 - h1) * (w * w) := by grind
  omega
