-- Prove2me | solution 1 for HunterOddResolution.euler_partial_fraction_cleared
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:50:01.444219+00:00
-- url     : https://prove2.me/submissions/0c96d005-af87-4898-afd2-dc870a34c195

theorem solution (t1 t2 t3 : Int) :
    (t3 - t2) - (t3 - t1) + (t2 - t1) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  calc
    t3 + -t2 + (-t3 + t1) + (t2 + -t1)
      = (t3 + -t3) + (-t2 + t2) + (t1 + -t1) := by
          simp only [Int.add_assoc, Int.add_comm, Int.add_left_comm]
    _ = 0 := by simp [Int.add_right_neg, Int.add_left_neg]
