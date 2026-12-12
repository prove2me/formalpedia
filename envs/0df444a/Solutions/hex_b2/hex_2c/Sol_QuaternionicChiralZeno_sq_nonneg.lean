-- Prove2me | solution 1 for QuaternionicChiralZeno.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:52:58.067452+00:00
-- url     : https://prove2.me/submissions/f9db3ee9-fc4b-431c-ba35-e5c2499eb1c6

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Int.mul_nonneg hn hn
