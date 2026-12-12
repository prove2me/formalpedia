-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.drg_master_constant_mode
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:06:57.624629+00:00
-- url     : https://prove2.me/submissions/9aa7e66c-7de1-44a6-a259-0bc8bcdf91f0

theorem solution (v k a1 c2 : Int) :
    ((2 * k + a1) * c2 - 4 * k + 4 * c2) * v - (2 * c2 - 4) * k * v - 4 * c2 * (v - 1)
      = (a1 * v + 4) * c2 := by
  grind
