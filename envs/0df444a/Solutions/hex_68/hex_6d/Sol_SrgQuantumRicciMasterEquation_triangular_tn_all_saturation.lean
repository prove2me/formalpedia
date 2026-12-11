-- Prove2me | solution 1 for SrgQuantumRicciMasterEquation.triangular_tn_all_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:57:06.632985+00:00
-- url     : https://prove2.me/submissions/65e8b03b-4866-4d18-892a-702b985739a9

import Mathlib
theorem solution (n : Int) (hn : n ≥ 4) :
    let k := 2 * (n - 2)
    let lam := n - 2
    let mu := 4
    let f16 (x : Int) := 4 * (x * x - lam * x) + (2 * k + lam) * mu - 4 * k + 4 * mu
    f16 (n - 4) = 4 * (n + 6) ∧
    f16 0 = 4 * (3 * n - 2) ∧
    f16 (-2) = 4 * (5 * n - 2) ∧
    (n - 2) * n * (n - 1) + 8 < (n + 6) * n * (n - 1) ∧
    n + 6 ≤ 3 * n - 2 ∧
    3 * n - 2 < 5 * n - 2 := by
  intro k lam mu f16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [f16, k, lam, mu]; ring
  · simp only [f16, k, lam, mu]; ring
  · simp only [f16, k, lam, mu]; ring
  · have h : (0:Int) < n * (n - 1) := mul_pos (by omega) (by omega)
    nlinarith
  · omega
  · omega
