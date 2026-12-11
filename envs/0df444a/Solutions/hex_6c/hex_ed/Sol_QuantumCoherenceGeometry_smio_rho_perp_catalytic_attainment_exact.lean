-- Prove2me | solution 1 for QuantumCoherenceGeometry.smio_rho_perp_catalytic_attainment_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:27:36.579472+00:00
-- url     : https://prove2.me/submissions/292d20dd-7beb-4d1a-a9b9-d9338ecd99e7

import Mathlib
theorem solution (d m k : Int)
    (hd : 2 ≤ d) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let num := d * k - d + 1
    let den := (d - 1) * (m * k - 1)
    0 < num ∧
    num ≤ den ∧
    (m - 1) * num - (m * k - 1) = (k - 1) * ((d - 1) * (m - 1) - 1) ∧
    (3 ≤ d → 2 ≤ k → m * k - 1 < (m - 1) * num) := by
  intro num den
  have hk0 : 0 ≤ k - 1 := by omega
  have hd0 : 0 ≤ d - 2 := by omega
  have hm0 : 0 ≤ m - 2 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < d * k - d + 1
    nlinarith
  · show d * k - d + 1 ≤ (d - 1) * (m * k - 1)
    nlinarith [mul_nonneg hk0 hd0, mul_nonneg (mul_nonneg hk0 hd0) hm0, mul_nonneg hk0 hm0, mul_nonneg hd0 hm0]
  · show (m - 1) * (d * k - d + 1) - (m * k - 1) = (k - 1) * ((d - 1) * (m - 1) - 1)
    ring
  · intro h3 h2
    show m * k - 1 < (m - 1) * (d * k - d + 1)
    have : 0 ≤ k - 2 := by omega
    have : 0 ≤ d - 3 := by omega
    nlinarith [mul_nonneg hk0 hd0, mul_nonneg (mul_nonneg hk0 hd0) hm0, mul_nonneg hk0 hm0, mul_nonneg hd0 hm0, mul_nonneg ‹0 ≤ k-2› ‹0 ≤ d-3›, mul_nonneg (mul_nonneg ‹0 ≤ k-2› ‹0 ≤ d-3›) hm0, mul_nonneg ‹0 ≤ k-2› hm0]
