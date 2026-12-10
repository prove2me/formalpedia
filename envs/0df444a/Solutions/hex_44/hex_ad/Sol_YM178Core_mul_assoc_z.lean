-- Prove2me | solution 1 for YM178Core.mul_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:33:52.659524+00:00
-- url     : https://prove2.me/submissions/3564a2cc-3f40-4fc7-ac66-01f34d794693

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ (a * b) c, ih, Nat.mul_succ b c, Nat.mul_add]
