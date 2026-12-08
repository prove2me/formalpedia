-- Prove2me | solution 1 for K4BgFieldLFQ4Certs.cert_thm2_k4_largefield_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:55:22.49704+00:00
-- url     : https://prove2.me/submissions/588524a5-8411-404d-b6b1-586c91be3d38

theorem solution :
    (Nat.blt 3 4 = true) ∧
    (4 * 2 = 8) ∧
    (3 * 3 = 9) ∧
    (3 * 5 = 15) ∧
    (Nat.blt (8 * 3) (2 * 15) = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
