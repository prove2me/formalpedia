-- Prove2me | solution 1 for BiasedGraphLorentzianWall.canonical_quotient_two_pos_above_wall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:59:34.576117+00:00
-- url     : https://prove2.me/submissions/49b661a2-232d-453d-9f14-644c19fe948d

theorem solution
    (r a d : Int) (hr : r ≥ 2) (ha : a > 0) (hd : d > 0)
    (hgt : a * (r - 1) > 2 * r * d) :
    a * (r - 1) - 2 * r * d > 0 ∧ a * (r - 1) + d > 0 := by
  have h1 : r - 1 ≥ 1 := by omega
  have h2 : a * (r - 1) ≥ a * 1 := Int.mul_le_mul_of_nonneg_left h1 (by omega)
  omega
