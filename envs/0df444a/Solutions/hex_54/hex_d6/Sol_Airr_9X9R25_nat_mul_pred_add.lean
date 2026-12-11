-- Prove2me | solution 1 for Airr_9X9R25.nat_mul_pred_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:30:18.860392+00:00
-- url     : https://prove2.me/submissions/c32b8e1f-4854-4321-ab75-1a598ec2007b

theorem solution (a N : Nat) (ha : 1 ≤ a) :
    (a - 1) * N + N = a * N := by
  have h : (a - 1 + 1) * N = (a - 1) * N + N := by rw [Nat.add_mul, Nat.one_mul]
  have ha1 : a - 1 + 1 = a := by omega
  rw [ha1] at h
  exact h.symm ▸ rfl
