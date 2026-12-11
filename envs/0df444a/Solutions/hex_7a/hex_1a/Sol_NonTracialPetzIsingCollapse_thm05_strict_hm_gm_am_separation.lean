-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm05_strict_hm_gm_am_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:56:12.582224+00:00
-- url     : https://prove2.me/submissions/11c1727c-2c23-474f-8f19-0932cc52098c

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX
import Theorems.hex_56.hex_3a.Thm_NonTracialPetzIsingCollapse_thm01_sld_minus_harmonic_exact_square

open NonTracialPetzIsingCollapse

theorem solution (a d : Int) (ha : a > 0) (had : a < d) (hne : 2 * a ≠ d) :
    4 * (2 * a * (d - a)) * (2 * a * (d - a)) < 4 * a * (d - a) * d * d ∧
    4 * a * (d - a) * d * d < d * d * d * d := by
  have hsq : (2 * a - d) * (2 * a - d) > 0 := by
    by_cases h : 2 * a - d > 0
    · exact Int.mul_pos h h
    · have hlt : d - 2 * a > 0 := by omega
      have := Int.mul_pos hlt hlt
      grind
  have hprod : a * (d - a) > 0 := Int.mul_pos ha (by omega)
  have h4prod : 4 * a * (d - a) > 0 := by
    have : 4 * a * (d - a) = 4 * (a * (d - a)) := by grind
    omega
  have h1 : 4 * a * (d - a) * (d * d - 4 * a * (d - a)) > 0 := by
    have heq : d * d - 4 * a * (d - a) = (2 * a - d) * (2 * a - d) := thm01_sld_minus_harmonic_exact_square a d
    rw [heq]
    exact Int.mul_pos h4prod hsq
  have h2 : d * d * (d * d - 4 * a * (d - a)) > 0 := by
    have heq : d * d - 4 * a * (d - a) = (2 * a - d) * (2 * a - d) := thm01_sld_minus_harmonic_exact_square a d
    rw [heq]
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) hsq
  grind
