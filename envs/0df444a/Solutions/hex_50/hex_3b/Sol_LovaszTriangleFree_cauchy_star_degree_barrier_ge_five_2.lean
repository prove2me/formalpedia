-- Prove2me | solution 2 for LovaszTriangleFree.cauchy_star_degree_barrier_ge_five
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:46:22.652312+00:00
-- url     : https://prove2.me/submissions/9c85015e-ac90-4b13-8af2-1ce064a6cc09

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (d m : Nat)
    (hcauchy : d ≤ m * m)
    (hgt3 : 2 * m < d) :
    5 ≤ d := by
  by_cases h : 5 ≤ d
  · exact h
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> omega
