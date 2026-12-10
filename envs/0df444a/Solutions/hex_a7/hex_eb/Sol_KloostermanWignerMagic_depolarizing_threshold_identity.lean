-- Prove2me | solution 1 for KloostermanWignerMagic.depolarizing_threshold_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:46:43.928936+00:00
-- url     : https://prove2.me/submissions/36e6739b-336c-45df-a264-5ff7c2ae4357

theorem solution (p eps_num eps_den : Int) :
    (eps_den - eps_num) * (-p) + eps_num = eps_num * (p + 1) - p * eps_den := by
  grind
