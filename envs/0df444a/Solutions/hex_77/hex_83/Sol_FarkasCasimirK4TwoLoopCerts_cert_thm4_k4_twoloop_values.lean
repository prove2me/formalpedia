-- Prove2me | solution 1 for FarkasCasimirK4TwoLoopCerts.cert_thm4_k4_twoloop_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:20:02.678739+00:00
-- url     : https://prove2.me/submissions/63c2a84a-8b05-4068-954c-f49ee691e130

theorem solution :
    (8 * (18 - 9) * 8 = 3 * (64 * 3)) ∧
    (8 * (27 + 3 - 24) * 8 = 3 * 128) ∧
    (15 * (32 - 9) = 345) ∧
    (15 * (48 + 3 - 32) = 285) ∧
    (Nat.blt 345 (2 * 285) = true) ∧
    (24 * (50 - 9) = 8 * 123) ∧
    (24 * (75 + 3 - 40) = 16 * 57) ∧
    (Nat.blt 123 (5 * 57) = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
