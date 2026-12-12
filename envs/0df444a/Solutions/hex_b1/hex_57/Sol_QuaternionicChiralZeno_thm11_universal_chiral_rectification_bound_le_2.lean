-- Prove2me | solution 1 for QuaternionicChiralZeno.thm11_universal_chiral_rectification_bound_le_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:54:59.411972+00:00
-- url     : https://prove2.me/submissions/1a59c4c6-46db-436b-aa66-d49015bbde8e

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution
    (S P v : Int) (hv_root : v * v * v - S * v + P = 0) (hv_min : S ≤ 3 * v * v) (hv_pos : 0 ≤ v) :
    (-2 * v) * (-2 * v) * (-2 * v) - S * (-2 * v) + P ≤ 0 := by
  have h1 : (-2 * v) * (-2 * v) * (-2 * v) - S * (-2 * v) + P = 3 * (P - 2 * v * v * v) := by grind
  have h2 : P = S * v - v * v * v := by omega
  have h3 : 0 ≤ (3 * v * v - S) * v := Int.mul_nonneg (by omega) hv_pos
  have h4 : P - 2 * v * v * v = -((3 * v * v - S) * v) := by grind
  omega
