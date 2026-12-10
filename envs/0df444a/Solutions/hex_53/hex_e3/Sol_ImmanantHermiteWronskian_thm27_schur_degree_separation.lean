-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm27_schur_degree_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:39:05.843528+00:00
-- url     : https://prove2.me/submissions/63deece2-689a-4db1-bafa-f8841c637947

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (k1 k2 : Nat) (hlt : k1 < k2) :
    2 * (k1 / 2) ≠ 2 * (k2 / 2) ∨ (k1 = 2 * (k1 / 2) ∧ k2 = 2 * (k1 / 2) + 1) := by
  by_cases h : k1 / 2 = k2 / 2
  · right
    exact ⟨by omega, by omega⟩
  · left
    omega
