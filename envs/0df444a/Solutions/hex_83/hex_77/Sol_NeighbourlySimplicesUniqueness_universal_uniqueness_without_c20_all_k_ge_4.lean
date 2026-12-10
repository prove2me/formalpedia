-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.universal_uniqueness_without_c20_all_k_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:37:10.249123+00:00
-- url     : https://prove2.me/submissions/42f0e9ab-4f39-44b3-be98-56fe628159f9

theorem solution
    (g r r2 : Nat) (hg : g ≥ 12) (hr : r ≥ 1) (hr2 : r2 ≤ r)
    (hpen : (g - 2) * (60 * r - 36 * r2) ≤ 120) : False := by
  have h1 : 60 * r - 36 * r2 ≥ 24 := by omega
  have h2 : (g - 2) * (60 * r - 36 * r2) ≥ 10 * 24 := Nat.mul_le_mul (by omega) h1
  omega
