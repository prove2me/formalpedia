-- Prove2me | solution 1 for QuantumEpigenetics.T15_waddington_dissipation_nonpos_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:02:33.671622+00:00
-- url     : https://prove2.me/submissions/4440f1bc-7451-4ed5-96a7-34af9c045c1d

import Theorems.hex_1e.hex_6d.Thm_QuantumEpigenetics_sq_nonneg

open QuantumEpigenetics

theorem solution (l1 l2 l3 f1 f2 f3 : Int)
    (h1 : 0 < l1) (h2 : 0 < l2) (h3 : 0 < l3) :
    0 ≤ f1 * f1 * l2 * l3 + f2 * f2 * l1 * l3 + f3 * f3 * l1 * l2 := by
  have a1 : 0 ≤ f1 * f1 * l2 * l3 :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg f1) (by omega)) (by omega)
  have a2 : 0 ≤ f2 * f2 * l1 * l3 :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg f2) (by omega)) (by omega)
  have a3 : 0 ≤ f3 * f3 * l1 * l2 :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg f3) (by omega)) (by omega)
  omega
