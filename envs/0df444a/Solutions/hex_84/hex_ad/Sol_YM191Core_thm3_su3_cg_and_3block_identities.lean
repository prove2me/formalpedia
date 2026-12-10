-- Prove2me | solution 1 for YM191Core.thm3_su3_cg_and_3block_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:36:12.578094+00:00
-- url     : https://prove2.me/submissions/19a5969a-caf1-4571-8d49-b5a2fbe1e8fe

theorem solution :
    (3 * 6 = 8 + 10) ∧
    (3 * 6 = 3 + 15) ∧
    (3 * 8 = 3 + 6 + 15) ∧
    (16 + 15 = 31) ∧
    (16 * 15 - 96 = 144) ∧
    (1 + 4 * 96 = 385) ∧
    (6 * 3 + 6 * 2 = 30) ∧
    (6 * 3 + 20 = 38) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
