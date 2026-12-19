-- Prove2me | solution 1 for mo_107981
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:40:33.871001+00:00
-- url     : https://prove2.me/submissions/8d3dec42-e7b6-4287-8108-1aeb420a9080

import Mathlib
set_option autoImplicit false

namespace Mo107981
theorem main : ∀ p q s : ℝ, 0 < q*s → 0 ≤ 1-4*p*q*s^2 →
  let d := Real.sqrt (1-4*p*q*s^2)
  let lo := (1-d)/(2*q*s)
  let hi := (1+d)/(2*q*s)
  lo = p*s + q*s*lo^2 ∧ hi = p*s + q*s*hi^2 ∧ lo ≤ hi := by
  intro p q s ha hD d lo hi
  have hd2 : d^2 = 1-4*p*q*s^2 := Real.sq_sqrt hD
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hq : q ≠ 0 := left_ne_zero_of_mul ha.ne'
  have hs : s ≠ 0 := right_ne_zero_of_mul ha.ne'
  have hpos : 0 < 2*q*s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show (1-d)/(2*q*s) = p*s + q*s*((1-d)/(2*q*s))^2
    field_simp
    nlinarith [hd2]
  · show (1+d)/(2*q*s) = p*s + q*s*((1+d)/(2*q*s))^2
    field_simp
    nlinarith [hd2]
  · show (1-d)/(2*q*s) ≤ (1+d)/(2*q*s)
    apply div_le_div_of_nonneg_right _ hpos.le
    linarith
end Mo107981

theorem solution : ∀ p q s : ℝ, 0 < q*s → 0 ≤ 1-4*p*q*s^2 →
  let d := Real.sqrt (1-4*p*q*s^2)
  let lo := (1-d)/(2*q*s)
  let hi := (1+d)/(2*q*s)
  lo = p*s + q*s*lo^2 ∧ hi = p*s + q*s*hi^2 ∧ lo ≤ hi := Mo107981.main
