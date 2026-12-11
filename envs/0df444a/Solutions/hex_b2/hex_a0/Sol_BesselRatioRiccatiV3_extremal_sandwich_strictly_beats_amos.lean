-- Prove2me | solution 1 for BesselRatioRiccatiV3.extremal_sandwich_strictly_beats_amos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:31:06.225311+00:00
-- url     : https://prove2.me/submissions/b5bcf8e5-b51e-4a33-b563-2b942318803b

import Theorems.hex_8b.hex_e9.Thm_BesselRatioRiccatiV3_lt_of_sq_lt_sq

open BesselRatioRiccatiV3

theorem solution
    (n q xN sUA sUO sLO sLA : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN)
    (hUA : 0 < sUA) (hUO : 0 < sUO) (hLO : 0 < sLO) (hLA : 0 < sLA)
    (hqUA : sUA * sUA = (2 * n + q) * (2 * n + q) + xN * xN)
    (hqUO : sUO * sUO = (2 * n + q) * (2 * n + 3 * q) + xN * xN)
    (hqLO : sLO * sLO = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN)
    (hqLA : sLA * sLA = (2 * n + 2 * q) * (2 * n + 2 * q) + xN * xN) :
    ((2 * n + q) + sUA < (2 * n + q) + sUO) ∧
    ((2 * n + q) + sUO < (2 * n + q) + sLO) ∧
    ((2 * n + q) + sLO < (2 * n + 2 * q) + sLA) := by
  have h1sq : sUA * sUA < sUO * sUO := by
    have : 0 < 2 * q * (2 * n + q) := Int.mul_pos (by omega) (by omega)
    grind
  have h1 : sUA < sUO := lt_of_sq_lt_sq sUA sUO hUA hUO h1sq
  have h2sq : sUO * sUO < sLO * sLO := by
    have : 0 < 2 * q * (2 * n + 3 * q) := Int.mul_pos (by omega) (by omega)
    grind
  have h2 : sUO < sLO := lt_of_sq_lt_sq sUO sLO hUO hLO h2sq
  have hLO_gt : 2 * n + 3 * q < sLO := by
    have hx2 : 0 < xN * xN := Int.mul_pos hx hx
    exact lt_of_sq_lt_sq (2 * n + 3 * q) sLO (by omega) hLO (by omega)
  have hLA_gt : 2 * n + 2 * q < sLA := by
    have hx2 : 0 < xN * xN := Int.mul_pos hx hx
    exact lt_of_sq_lt_sq (2 * n + 2 * q) sLA (by omega) hLA (by omega)
  have hsum_gt : 4 * n + 5 * q < sLO + sLA := by omega
  have h3prod : (sLO - sLA) * (sLO + sLA) < q * (sLO + sLA) := by
    have hdiff : (sLO - sLA) * (sLO + sLA) = q * (4 * n + 5 * q) := by grind
    have hmul : 0 < q * ((sLO + sLA) - (4 * n + 5 * q)) := Int.mul_pos hq (by omega)
    grind
  have h3 : sLO - sLA < q := by
    by_cases hlt : sLO - sLA < q
    · exact hlt
    · have : 0 ≤ ((sLO - sLA) - q) * (sLO + sLA) := Int.mul_nonneg (by omega) (by omega)
      grind
  exact ⟨by omega, by omega, by omega⟩
