-- Prove2me | solution 1 for MitoAtpModulationCert.eyring_passive_catalytic_barrier_310k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:58:51.027683+00:00
-- url     : https://prove2.me/submissions/1c61c0c2-0f56-497a-b42f-f9d75b4ec5db

theorem solution :
    2545 * 120000 < 26713 * 11437 /\
    26713 * 143 < 2547 * 1500 := by
  exact ⟨by decide, by decide⟩
