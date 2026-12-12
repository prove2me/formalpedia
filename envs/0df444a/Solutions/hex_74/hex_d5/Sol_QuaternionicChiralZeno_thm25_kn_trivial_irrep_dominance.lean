-- Prove2me | solution 1 for QuaternionicChiralZeno.thm25_kn_trivial_irrep_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:58:48.564126+00:00
-- url     : https://prove2.me/submissions/03ab38c0-ca89-410e-b24f-b9820462d2ce

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (N : Int) (hN : 2 ≤ N) :
    ((N + 2) + (3 * N + 2) * (N - 1) = 3 * N * N)
    ∧ (2 * N * (N + 2) ≤ 6 * N * N * N) := by
  refine ⟨by grind, ?_⟩
  have h3 : 0 ≤ (N - 1) * (3 * N + 2) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ 2 * N * ((N - 1) * (3 * N + 2)) := Int.mul_nonneg (by omega) h3
  have h5 : 6 * N * N * N - 2 * N * (N + 2) = 2 * N * ((N - 1) * (3 * N + 2)) := by grind
  omega
