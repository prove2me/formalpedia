-- Prove2me | solution 1 for YM206.thm4_4orb_hex_nullspace_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:24:14.403543+00:00
-- url     : https://prove2.me/submissions/22129983-5a70-48e1-91bc-4dd33c9235a5

theorem solution :
    -- c0: 10*1 - 4*6 + 2*16 - 1*18 = 0
    (10 * 1 + 2 * 16 = 4 * 6 + 18) ∧
    -- c2 (x 18): 10*(-1) - 4*(-12) + 2*(-64) - 1*(-90) = 0
    (10 * 1 + 2 * 64 = 4 * 12 + 90) ∧
    -- c4_ax (x 720): 10*1 - 4*26 + 2*256 - 1*418 = 0
    (10 * 1 + 2 * 256 = 4 * 26 + 418) ∧
    -- c4_dg2 (x 576): 10*1 - 4*26 + 2*256 - 1*418 = 0
    (10 * 1 + 2 * 256 = 4 * 26 + 418) :=
  ⟨rfl, rfl, rfl, rfl⟩
