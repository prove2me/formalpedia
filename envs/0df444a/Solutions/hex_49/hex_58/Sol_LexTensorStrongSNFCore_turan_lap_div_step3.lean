-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_lap_div_step3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:02:51.75402+00:00
-- url     : https://prove2.me/submissions/52ffd6bf-9399-4287-b28e-73f8c82285c3

theorem solution (a m : Nat) : (a - 1) * m * m ∣ a * ((a - 1) * m * m) :=
  ⟨a, Nat.mul_comm a _⟩
