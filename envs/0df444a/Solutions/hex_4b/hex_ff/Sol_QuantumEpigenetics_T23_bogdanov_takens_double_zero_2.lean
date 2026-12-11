-- Prove2me | solution 2 for QuantumEpigenetics.T23_bogdanov_takens_double_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:04:47.901858+00:00
-- url     : https://prove2.me/submissions/ca71faec-5b98-4125-9fdf-c6a90dc7c8da

theorem solution (w : Int) :
    let g := 2 * w
    let m := w
    (2 * m - g = 0) ∧ (m * (m - g) + w * w = 0) := by
  dsimp only
  refine ⟨by omega, ?_⟩
  have h1 : w - 2 * w = -w := by omega
  rw [h1, Int.mul_neg]
  omega
