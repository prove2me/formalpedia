-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_signless_div_step34
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:03:03.307134+00:00
-- url     : https://prove2.me/submissions/6a07a093-fb83-4262-a47f-c74372cafa11

theorem solution (a m : Nat) :
    ((a - 1) * m * m ∣ (a - 2) * ((a - 1) * m * m)) ∧
    ((a - 2) * ((a - 1) * m * m) ∣ 2 * ((a - 2) * ((a - 1) * m * m))) :=
  ⟨⟨a - 2, Nat.mul_comm (a - 2) _⟩, ⟨2, Nat.mul_comm 2 _⟩⟩
