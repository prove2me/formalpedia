-- Prove2me | solution 1 for LineGraphCore.rook_sym_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:48:35.577019+00:00
-- url     : https://prove2.me/submissions/dd5eada4-6aa1-499f-a281-9fad2b5aafb3

theorem solution (m : Nat) :
    2 * (m - 2) ∣ 2 * (m - 1) * (m - 2) := by
  refine ⟨m - 1, ?_⟩
  rw [Nat.mul_assoc 2 (m - 2) (m - 1), Nat.mul_comm (m - 2) (m - 1), ← Nat.mul_assoc]
