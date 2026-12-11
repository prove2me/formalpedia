-- Prove2me | solution 1 for HeisenbergSU3Chasms.s2_d3_schur_sos_and_tight
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:06:39.376653+00:00
-- url     : https://prove2.me/submissions/c34b4bec-8b22-4082-baff-d3bc38a6168c

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (x1 x2 z1 z2 : Rat) :
    let Q := (3 / 2 : Rat) * (x1*x1 + x2*x2 + z1*z1 + z2*z2) - 2*x1*x2 - 2*z1*z2 +
             2*(x1 + x2)*(z1 + z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    0 ≤ Q - (-3 / 2) * N ∧
    ((3 / 2 : Rat) * 4 - 2 - 2 + 2 * 2 * (-2) = (-3 / 2) * 4) := by
  have sq : ∀ a : Rat, 0 ≤ a * a := by
    intro a
    rcases (Rat.le_total : (0:Rat) ≤ a ∨ a ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -a := by grind
      have := Rat.mul_nonneg h' h'
      grind
  intro Q N
  have e : Q - (-3 / 2) * N = (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) + 2 * ((x1 - x2) * (x1 - x2)) + 2 * ((z1 - z2) * (z1 - z2)) := by
    simp only [Q, N]; grind
  refine ⟨?_, by grind⟩
  rw [e]
  have h1 := sq (x1 + x2 + z1 + z2); have h2 := sq (x1 - x2); have h3 := sq (z1 - z2)
  grind
