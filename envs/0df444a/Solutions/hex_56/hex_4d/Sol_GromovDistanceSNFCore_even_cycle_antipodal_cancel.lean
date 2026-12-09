-- Prove2me | solution 1 for GromovDistanceSNFCore.even_cycle_antipodal_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:05:11.797958+00:00
-- url     : https://prove2.me/submissions/6d519f35-412d-4c3b-9cae-31ccfbac8e84

theorem solution (dxi dxki dx0 dxk d0i d0ki k : Int)
    (h1 : dxi + dxki = k) (h2 : dx0 + dxk = k) (h3 : d0i + d0ki = k) :
    (dxi - d0i - dx0) + (dxki - d0ki - dx0) - (dxk - k - dx0) = 0 := by
  omega
