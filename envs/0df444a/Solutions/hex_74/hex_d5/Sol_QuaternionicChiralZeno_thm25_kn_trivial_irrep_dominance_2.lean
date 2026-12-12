-- Prove2me | solution 2 for QuaternionicChiralZeno.thm25_kn_trivial_irrep_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:59:09.455792+00:00
-- url     : https://prove2.me/submissions/0782034b-1526-4832-b5b6-a35f35722296

import Mathlib
import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat
theorem solution (N : Int) (hN : 2 ≤ N) :
    ((N + 2) + (3 * N + 2) * (N - 1) = 3 * N * N)
    ∧ (2 * N * (N + 2) ≤ 6 * N * N * N) := by
  refine ⟨by ring, by nlinarith [mul_nonneg (by omega : (0:Int) ≤ N) (by omega : (0:Int) ≤ N - 2), mul_nonneg (mul_nonneg (by omega : (0:Int) ≤ N) (by omega : (0:Int) ≤ N)) (by omega : (0:Int) ≤ N - 1)]⟩
