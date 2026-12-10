-- Prove2me | solution 1 for YM134Certs.range2_rp_dichotomy_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:29:53.727407+00:00
-- url     : https://prove2.me/submissions/4bfc11d8-2ff9-414b-800f-d2e70fb1353d

theorem solution :
    (12 == 4 * 3) = true ∧
    Nat.blt 0 11144919 = true ∧
    Nat.blt 0 598455 = true ∧
    (2205 == 45 * 49) = true :=
  ⟨rfl, rfl, rfl, rfl⟩
