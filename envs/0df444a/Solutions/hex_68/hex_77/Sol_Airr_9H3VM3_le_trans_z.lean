-- Prove2me | solution 1 for Airr_9H3VM3.le_trans_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:56:57.068743+00:00
-- url     : https://prove2.me/submissions/c621e798-0a46-4a38-9db4-542c33c49b18

theorem solution {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction h2 with
  | refl => exact h1
  | step _ ih => exact Nat.le.step ih
