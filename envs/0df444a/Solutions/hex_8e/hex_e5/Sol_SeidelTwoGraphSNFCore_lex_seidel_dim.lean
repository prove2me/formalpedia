-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.lex_seidel_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:53:50.168167+00:00
-- url     : https://prove2.me/submissions/fa8edb14-a810-4038-b2c2-205f7b9cd7dc

theorem solution (n m : Nat) (hm : m ≥ 1) :
    n * (m - 1) + n = n * m := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ]
