-- Prove2me | solution 2 for YM247.bad_plaquette_exponent_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:22:51.289548+00:00
-- url     : https://prove2.me/submissions/72e23594-d9a4-4039-91ee-653c4d02536e

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem solution (gamma M betaF T E : Int)
    (hg : 0 ≤ gamma) (hE : 0 ≤ E) (hTE : E ≤ T)
    (hdom : 2 * M * (betaF * betaF) ≤ gamma * E) :
    gamma * (E * E) ≤ 2 * gamma * (T * T) - 2 * M * (betaF * betaF) * T := by
  have hT : 0 ≤ T := by omega
  have hstep1 : gamma * E ≤ gamma * T := Int.mul_le_mul_of_nonneg_left hTE hg
  have hstep2 : 2 * M * (betaF * betaF) ≤ gamma * T := by omega
  have hstep3 : 2 * M * (betaF * betaF) * T ≤ gamma * T * T :=
    Int.mul_le_mul_of_nonneg_right hstep2 hT
  have hTT : gamma * T * T = gamma * (T * T) := Int.mul_assoc gamma T T
  have h2TT : 2 * gamma * (T * T) = 2 * (gamma * (T * T)) := Int.mul_assoc 2 gamma (T * T)
  have hE2 : E * E ≤ T * T := by
    have a1 : E * E ≤ E * T := Int.mul_le_mul_of_nonneg_left hTE hE
    have a2 : E * T ≤ T * T := Int.mul_le_mul_of_nonneg_right hTE hT
    omega
  have hstep4 : gamma * (E * E) ≤ gamma * (T * T) :=
    Int.mul_le_mul_of_nonneg_left hE2 hg
  omega
