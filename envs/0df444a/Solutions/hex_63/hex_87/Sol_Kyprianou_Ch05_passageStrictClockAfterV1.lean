-- Prove2me | solution 1 for Kyprianou.Ch05.passageStrictClockAfterV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:00:52.550154+00:00
-- url     : https://prove2.me/submissions/3e16bcd4-12f7-4089-9702-35a36f74fd47

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

/-- A monotone path strictly exceeds a level at every time strictly greater than the infimum of its positive crossing times. -/
theorem solution (f : NNReal → ℝ) (hf : Monotone f) (x : ℝ)
    (t : NNReal) (ht : (sInf ((fun s : NNReal => (s : WithTop NNReal)) ''
      {s : NNReal | 0 < s ∧ x < f s})) < (t : WithTop NNReal)) : x < f t := by
  by_contra hn
  have hle : f t ≤ x := le_of_not_gt hn
  have hlow : (t : WithTop NNReal) ≤
      sInf ((fun s : NNReal => (s : WithTop NNReal)) ''
        {s : NNReal | 0 < s ∧ x < f s}) := by
    apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    have hts : t ≤ s := by
      by_contra hn'
      have hst : s ≤ t := le_of_lt (lt_of_not_ge hn')
      exact (not_lt_of_ge (le_trans (hf hst) hle)) hs.2
    exact WithTop.coe_le_coe.mpr hts
  exact (not_lt_of_ge hlow) ht

