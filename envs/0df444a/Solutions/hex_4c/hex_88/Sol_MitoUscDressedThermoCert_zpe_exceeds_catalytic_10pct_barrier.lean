-- Prove2me | solution 1 for MitoUscDressedThermoCert.zpe_exceeds_catalytic_10pct_barrier
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:38:42.134272+00:00
-- url     : https://prove2.me/submissions/61310be0-0698-4aa8-9d10-8879a13c7335

theorem solution :
    2546 * 29 < 7456 * 10 /\
    7456 < 2546 * 30 / 10 := by
  exact ⟨by omega, by omega⟩
