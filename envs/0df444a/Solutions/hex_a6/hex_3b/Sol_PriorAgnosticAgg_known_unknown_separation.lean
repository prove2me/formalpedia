-- Prove2me | solution 1 for PriorAgnosticAgg.known_unknown_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:30:13.011316+00:00
-- url     : https://prove2.me/submissions/8b17c8d4-1e85-4f65-97ab-00476db8c634

import Mathlib

namespace PriorAgnosticAgg

/-- Numerical comparisons stated in arXiv:2604.24517v2 (Section 1.1 p. 3 and Section 3.3 p. 15):
(1) strict separation between the known-state and unknown-state CI settings,
`(5√5−11)/8 < 0.0226 < 31/1326`; (2) the optimality gap of `f_{0.5168}` in the known-`{0,1}` setting,
`5·10⁻⁵ < 0.022599 − (5√5−11)/8 < 6·10⁻⁵`. -/
theorem known_unknown_separation :
    (5 * Real.sqrt 5 - 11) / 8 < 0.0226 ∧ (0.0226 : ℝ) < 31 / 1326 ∧
    5e-5 < 0.022599 - (5 * Real.sqrt 5 - 11) / 8 ∧ 0.022599 - (5 * Real.sqrt 5 - 11) / 8 < 6e-5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have lo : 2.2360679 < Real.sqrt 5 := by nlinarith
  have hi : Real.sqrt 5 < 2.236068 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (5 * Real.sqrt 5 - 11) / 8 < 0.0226 ∧ (0.0226 : ℝ) < 31 / 1326 ∧
    5e-5 < 0.022599 - (5 * Real.sqrt 5 - 11) / 8 ∧ 0.022599 - (5 * Real.sqrt 5 - 11) / 8 < 6e-5 :=
  known_unknown_separation
