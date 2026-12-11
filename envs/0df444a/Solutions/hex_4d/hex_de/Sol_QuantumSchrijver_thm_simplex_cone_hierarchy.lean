-- Prove2me | solution 1 for QuantumSchrijver.thm_simplex_cone_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:44:03.932036+00:00
-- url     : https://prove2.me/submissions/358dc468-c070-4afc-b899-8c524711e770

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    (7 : Int) < 2 * 4 ∧
    (52 : Int) < 2 * 27 ∧
    (2 : Int) * 6912 < 14047 ∧
    (5 : Int) * 27 < 52 * 3 ∧
    (421 : Int) * 3 < 5 * 256 := by
  norm_num
