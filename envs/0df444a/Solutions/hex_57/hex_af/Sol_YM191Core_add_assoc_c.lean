-- Prove2me | solution 1 for YM191Core.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:28:39.966471+00:00
-- url     : https://prove2.me/submissions/257db9ef-387b-4c6f-ae86-be944451b444

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c) := by
  intro c; omega
