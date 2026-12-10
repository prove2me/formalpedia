-- Prove2me | solution 1 for MitoUscDressedThermoCert.dressed_usc_falsification_decidability
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:39:10.169468+00:00
-- url     : https://prove2.me/submissions/15e01257-8d16-4005-a7a1-3d76e3c7f971

theorem solution :
    2 * 256 > 7 * 71 /\
    64 * 500000 > 5180 * 6177 /\
    6177 < 6305 /\
    53 * 7456 < 400700 /\
    400700 < 54 * 7456 /\
    2546 * 29 < 7456 * 10 := by
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
