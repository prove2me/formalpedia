-- Prove2me | solution 1 for YM135Certs.barta_and_sun_metastability_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:11:30.034021+00:00
-- url     : https://prove2.me/submissions/484fbc49-e646-4dcb-9f06-d77717a62d15

theorem solution :
    (25 - 9 == 4 * 4) = true ∧
    (25 - 1 == 4 * 6) = true ∧
    Nat.blt (15 * 20 + 36) (19 * 21) = true ∧
    Nat.blt (31415927 * 31415927) (10 * 10000000 * 10000000) = true :=
  ⟨rfl, rfl, rfl, rfl⟩
