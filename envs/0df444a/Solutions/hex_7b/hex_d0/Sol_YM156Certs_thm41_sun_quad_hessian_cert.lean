-- Prove2me | solution 1 for YM156Certs.thm41_sun_quad_hessian_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T17:02:11.010001+00:00
-- url     : https://prove2.me/submissions/8cc4fdfd-0706-4f92-a06c-d2ebd70fb323

theorem solution :
    Nat.beq (4 * (8 - 1)) 28 = true ∧
    Nat.beq (2 * 8) 16 = true ∧
    Nat.beq (16 + 2 * 6) 28 = true ∧
    Nat.beq (4 * (6 - 1)) 20 = true ∧
    Nat.beq (12 + 2 * 4) 20 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
