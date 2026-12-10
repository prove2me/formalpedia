-- Prove2me | solution 1 for BiasedGraphLorentzianWall.canonical_quotient_det_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:59:23.352726+00:00
-- url     : https://prove2.me/submissions/9bc3acc2-b1d0-46b3-9855-d094a4364eb2

theorem solution (r a d : Int) (hr : r ≥ 2) (hd : d > 0) :
    a * (r - 1) - 2 * r * d ≤ 0 ↔ a * (r - 1) ≤ 2 * r * d := by
  have _ := hr
  have _ := hd
  omega
