-- Prove2me | solution 1 for SignlessIncidenceSNFCore.bicyclic_odd_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:07:25.378379+00:00
-- url     : https://prove2.me/submissions/bf9834b1-fd0d-4755-bdaa-f881cfb4c7a8

theorem solution (a b d : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    24 ≤ 4 * (a + b + 4 * d) := by omega
