-- Prove2me | solution 1 for QuantumKExtendibility.robustness_universal_strict_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:32:07.546544+00:00
-- url     : https://prove2.me/submissions/a0750d46-7f1b-42b5-9198-9b42ce6a02fe

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution
    (k m T D : Int) (hk : 2 ≤ k) (hTD : T < D) :
    m * (D - T) + (k + m - 1) * T < (k + m - 1) * D := by
  have hdiff : (k + m - 1) * D - (m * (D - T) + (k + m - 1) * T) = (k - 1) * (D - T) := by
    have h1 : (k + m - 1) * D - (k + m - 1) * T = (k + m - 1) * (D - T) := (Int.mul_sub _ _ _).symm
    have h2 : (k + m - 1) * (D - T) - m * (D - T) = ((k + m - 1) - m) * (D - T) := (Int.sub_mul _ _ _).symm
    have h3 : (k + m - 1) - m = k - 1 := by omega
    rw [h3] at h2
    omega
  have hpos : 0 < (k - 1) * (D - T) := Int.mul_pos (by omega) (by omega)
  omega
