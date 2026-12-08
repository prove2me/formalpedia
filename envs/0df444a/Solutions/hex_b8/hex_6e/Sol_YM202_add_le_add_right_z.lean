-- Prove2me | solution 1 for YM202.add_le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:28:49.921711+00:00
-- url     : https://prove2.me/submissions/1f626e41-ccb1-4cb1-82dc-02f78eff668c

theorem solution {a b : Nat} (h : a <= b) (c : Nat) : a + c <= b + c := by
  induction c with
  | zero => exact h
  | succ m ih =>
    have hs : ∀ x y : Nat, x <= y -> Nat.succ x <= Nat.succ y := by
      intro x y hxy
      induction hxy with
      | refl => exact Nat.le.refl
      | step _ ih2 => exact Nat.le.step ih2
    exact hs _ _ ih
