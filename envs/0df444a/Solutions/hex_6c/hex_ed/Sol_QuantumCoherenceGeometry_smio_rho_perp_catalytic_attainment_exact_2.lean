-- Prove2me | solution 2 for QuantumCoherenceGeometry.smio_rho_perp_catalytic_attainment_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:28:05.307068+00:00
-- url     : https://prove2.me/submissions/46a9b8eb-b0d8-4c01-bc1e-554d8244a189

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d m k : Int)
    (hd : 2 ≤ d) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let num := d * k - d + 1
    let den := (d - 1) * (m * k - 1)
    0 < num ∧
    num ≤ den ∧
    (m - 1) * num - (m * k - 1) = (k - 1) * ((d - 1) * (m - 1) - 1) ∧
    (3 ≤ d → 2 ≤ k → m * k - 1 < (m - 1) * num) := by
  have hnum : 0 < d * k - d + 1 := by
    have : 0 ≤ d * (k - 1) := Int.mul_nonneg (by omega) (by omega)
    have hrew : d * k - d + 1 = d * (k - 1) + 1 := by grind
    omega
  have hle : d * k - d + 1 ≤ (d - 1) * (m * k - 1) := by
    have hdm : 0 ≤ (d - 1) * m - d := by
      have h1 : 0 ≤ (d - 1) * (m - 2) := Int.mul_nonneg (by omega) (by omega)
      have h2 : (d - 1) * m - d = (d - 1) * (m - 2) + (d - 2) := by grind
      omega
    have hprod : 0 ≤ k * ((d - 1) * m - d) := Int.mul_nonneg (by omega) hdm
    have hrew : (d - 1) * (m * k - 1) - (d * k - d + 1) = k * ((d - 1) * m - d) := by grind
    omega
  have hid : (m - 1) * (d * k - d + 1) - (m * k - 1) = (k - 1) * ((d - 1) * (m - 1) - 1) := by grind
  refine ⟨hnum, hle, hid, fun hd3 hk2 => ?_⟩
  have h3 : 2 ≤ (d - 1) * (m - 1) := by
    have h_c : 0 ≤ (d - 1) * (m - 2) := Int.mul_nonneg (by omega) (by omega)
    have h_d : (d - 1) * (m - 1) = (d - 1) + (d - 1) * (m - 2) := by grind
    omega
  have hboost : 0 < (k - 1) * ((d - 1) * (m - 1) - 1) := mul_pos_int (by omega) (by omega)
  omega
