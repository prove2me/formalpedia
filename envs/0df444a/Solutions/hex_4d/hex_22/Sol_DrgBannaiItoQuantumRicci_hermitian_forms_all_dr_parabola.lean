-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.hermitian_forms_all_dr_parabola
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:04:35.080719+00:00
-- url     : https://prove2.me/submissions/a2509d65-e9c0-4a32-b266-18ce2320c634

import Mathlib

theorem solution (r R v : Int) (hr : r ≥ 2) (hR : R ≥ 16) (hv : v ≥ 16) :
    let c2 := r * (r - 1)
    let a1 := r - 2
    (2 * c2 - 4) * (R - 1) + (4 * c2 - a1 * a1) * (r + 1)
      = (r + 1) * (2 * (r - 2) * R + 3 * r * r - 2 * r) ∧
    (2 * (r - 2) * R + 3 * r * r - 2 * r) * v > 4 * c2 := by
  intro c2 a1
  refine ⟨by simp only [c2, a1]; ring, ?_⟩
  simp only [c2]
  have h1 : 2 * (r - 2) * R ≥ 0 := by
    have : r - 2 ≥ 0 := by linarith
    positivity
  have hE : 2 * (r - 2) * R + 3 * r * r - 2 * r ≥ 3 * r * r - 2 * r := by linarith
  have hp : 3 * r * r - 2 * r ≥ 0 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hv (le_trans hp hE)]
