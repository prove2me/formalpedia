-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_div_step1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:02:23.387176+00:00
-- url     : https://prove2.me/submissions/b66ce406-1316-4d7b-9879-6ccfdebe8fe2

theorem solution (a m : Nat) : (a - 1) ∣ (a - 1) * m :=
  ⟨m, rfl⟩
