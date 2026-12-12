-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.four_point_refinement_chain_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:23:24.632363+00:00
-- url     : https://prove2.me/submissions/1f963f3d-4f10-425b-94b8-2fdedca02e63

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (M I T : Int)
    (hMI : M ≤ I) (hIS : 3 * I ≤ 2 * M + T) :
    M ≤ T ∧
    6 * M ≤ 6 * I ∧
    6 * I ≤ 4 * M + 2 * T ∧
    4 * M + 2 * T ≤ 3 * M + 3 * T ∧
    3 * M + 3 * T ≤ 6 * T ∧
    (3 * M + 3 * T) - (4 * M + 2 * T) = T - M ∧
    6 * T - (3 * M + 3 * T) = 3 * (T - M) := by
  omega
