-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_n2_shattering_pigeonhole_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:19:55.404937+00:00
-- url     : https://prove2.me/submissions/6f341c33-998b-415e-955a-8cd45dc11420

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (x0 x1 x2 D : Int)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hsum : 2 * (x0 + x1 + x2) = 3 * D) :
    (∃ x : Int, (x = x0 ∨ x = x1 ∨ x = x2) ∧
      0 ≤ x ∧ D + 2 * x ≤ 2 * D ∧ 2 * D - 2 * x ≤ 2 * D) ∧
    (1 * 3 + 2 * 2 : Int) = 7 ∧
    (7 * 2 : Int) < 18 := by
  refine ⟨?_, by decide, by decide⟩
  by_cases h0 : 2 * x0 ≤ D
  · exact ⟨x0, Or.inl rfl, hx0, by omega, by omega⟩
  · by_cases h1 : 2 * x1 ≤ D
    · exact ⟨x1, Or.inr (Or.inl rfl), hx1, by omega, by omega⟩
    · exact ⟨x2, Or.inr (Or.inr rfl), hx2, by omega, by omega⟩
