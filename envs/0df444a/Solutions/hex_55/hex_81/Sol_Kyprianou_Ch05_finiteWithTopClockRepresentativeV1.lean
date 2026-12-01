-- Prove2me | solution 1 for Kyprianou.Ch05.finiteWithTopClockRepresentativeV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:11:28.978954+00:00
-- url     : https://prove2.me/submissions/135e0ca6-7aee-4e4e-bb10-63ecc02de48b

import Mathlib
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (tau : Omega → WithTop NNReal) (hTau : Measurable tau) :
    ∃ r : Omega → NNReal, Measurable r ∧
      ∀ w, tau w ≠ ⊤ → tau w = (r w : WithTop NNReal) := by
  refine ⟨fun w => (tau w).untopD 0, hTau.untopD 0, fun w hw => ?_⟩
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hw
  show tau w = (((tau w).untopD 0 : NNReal) : WithTop NNReal)
  rw [← hx]; rfl
