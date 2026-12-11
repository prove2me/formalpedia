-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm18_su2_spin_coherent_rayleigh_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:59:37.06047+00:00
-- url     : https://prove2.me/submissions/471dbf1f-a21a-4ff0-8dd7-b2f5ec2f630d

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (s j x z : Int)
    (hs : s > 0) (hj : j ≥ 0) (hball : x * x + z * z ≤ j * j) :
    s * (s + 2 * j) * (x * x) ≤ j * j * ((s + j - z) * (s + j - z)) := by
  have hident :
      j * j * ((s + j - z) * (s + j - z)) - s * (s + 2 * j) * (x * x)
        = ((s + j) * z - j * j) * ((s + j) * z - j * j)
          + s * (s + 2 * j) * (j * j - x * x - z * z) := by
    grind
  have hsq1 : ((s + j) * z - j * j) * ((s + j) * z - j * j) ≥ 0 := by
    by_cases h : (s + j) * z - j * j ≥ 0
    · exact Int.mul_nonneg h h
    · have h2 : j * j - (s + j) * z > 0 := by omega
      have := Int.mul_pos h2 h2
      grind
  have hpos : s * (s + 2 * j) > 0 := Int.mul_pos hs (by omega)
  have hsq2 : s * (s + 2 * j) * (j * j - x * x - z * z) ≥ 0 :=
    Int.mul_nonneg (by omega) (by omega)
  omega
