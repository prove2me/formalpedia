-- Prove2me | solution 1 for Airr_9NSB7N.my_sub2_le_sub1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:05:11.44441+00:00
-- url     : https://prove2.me/submissions/f06f2276-27bf-48bd-8935-7fc1866f4a62

theorem solution (n : Nat) : n - 2 <= n - 1 := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    cases k with
    | zero => exact Nat.le_refl 0
    | succ m =>
      have h1 : (m + 2) - 2 = m := rfl
      have h2 : (m + 2) - 1 = m + 1 := rfl
      exact Eq.subst (motive := fun z => z <= m + 1) (Eq.symm h1)
        (Eq.subst (motive := fun z => (m + 2) - 2 <= z) (Eq.symm h2) (Nat.le_succ m))
