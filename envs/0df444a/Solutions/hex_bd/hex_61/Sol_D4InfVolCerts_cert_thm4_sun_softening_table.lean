-- Prove2me | solution 1 for D4InfVolCerts.cert_thm4_sun_softening_table
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:39:19.571572+00:00
-- url     : https://prove2.me/submissions/3894afb8-12f0-4f80-8cd3-dd1d78d0e4fb

theorem solution :
    (64 * 2 = 128) ∧
    (64 * 3 = 192) ∧
    (64 * 4 = 256) ∧
    (64 * 5 = 320) ∧
    (Nat.blt 128 192 = true) ∧
    (Nat.blt 192 256 = true) ∧
    (Nat.blt 256 320 = true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
