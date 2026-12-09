-- Prove2me | solution 1 for Airr_9NSB7N.my_sub_add_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:04:43.087593+00:00
-- url     : https://prove2.me/submissions/5c740fcf-a351-4a7a-adc7-94c3d585f1a3

theorem solution : ∀ (m n : Nat), m <= n -> n - m + m = n
  | 0, n, _ => Nat.add_zero n
  | m + 1, 0, h => False.elim (Nat.not_succ_le_zero m h)
  | m + 1, n + 1, h => by
    have hmn : m <= n := Nat.le_of_succ_le_succ h
    have ih : n - m + m = n := solution m n hmn
    have h1 : (n + 1) - (m + 1) = n - m := Nat.succ_sub_succ n m
    have h2 : (n - m) + (m + 1) = ((n - m) + m) + 1 := Eq.symm (Nat.add_assoc (n - m) m 1)
    exact Eq.trans (congrArg (fun x => x + (m + 1)) h1) (Eq.trans h2 (congrArg (fun x => x + 1) ih))
