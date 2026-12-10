-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k8_c20_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:37:44.158093+00:00
-- url     : https://prove2.me/submissions/f081bc26-14af-4b40-8602-791e863551bd

theorem solution (r r2 c20 : Nat)
    (hcase : (r = 1 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 1))
    (hlp : 190 * (60 * r - 36 * r2) ≤ 190 * (4 * c20) + 120) :
    c20 ≥ 15 ∧ (r = 2 ∧ r2 = 1 → c20 ≥ 21) ∧ (r = 2 ∧ r2 = 0 → c20 ≥ 30) := by
  refine ⟨by omega, by omega, by omega⟩
