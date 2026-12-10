-- Prove2me | solution 2 for KloostermanWignerMagic.kloosterman_wigner_sum_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:43:20.501371+00:00
-- url     : https://prove2.me/submissions/22ab0add-6371-44f1-8e54-ba7a054f8fe0

theorem solution (p eps : Int) (heps : eps * eps = 1) :
    eps * (p - 1) - 2 * eps * (p - 1) + (p - 1) * eps * (p * eps + 1) = p * (p - 1) := by
  have hid : eps * (p - 1) - 2 * eps * (p - 1) + (p - 1) * eps * (p * eps + 1)
      = p * (p - 1) * (eps * eps) := by grind
  rw [hid, heps]
  omega
