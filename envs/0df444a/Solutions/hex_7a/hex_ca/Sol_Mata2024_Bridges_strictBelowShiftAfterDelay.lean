-- Prove2me | solution 1 for Mata2024.Bridges.strictBelowShiftAfterDelay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:37:32.594106+00:00
-- url     : https://prove2.me/submissions/d2b62fd0-d000-4da3-9ba1-24324924e9d0

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hBefore : ∀ t < s, a ≤ Y t) (hAfter : ∀ u, Y (s+u) = Z u) :
    let U : ℝ≥0∞ := Mata2024.strictBelow (fun t (_ : Unit) => Y t) a ()
    let V : ℝ≥0∞ := Mata2024.strictBelow (fun t (_ : Unit) => Z t) a ()
    U = (s:ℝ≥0∞)+V := by
  intro U V
  have key : {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, (fun t (_ : Unit) => Y t) r () < a ∧ t = (r : WithTop ℝ≥0)}
      = (fun x : ℝ≥0∞ => (s:ℝ≥0∞) + x) '' {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, (fun t (_ : Unit) => Z t) r () < a ∧ t = (r : WithTop ℝ≥0)} := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hsr : s ≤ r := by
        by_contra hlt
        exact absurd (hBefore r (not_le.mp hlt)) (not_le.mpr hr)
      refine ⟨((r - s : ℝ≥0) : WithTop ℝ≥0), ⟨r - s, ?_, rfl⟩, ?_⟩
      · show Z (r - s) < a
        rw [← hAfter, add_tsub_cancel_of_le hsr]; exact hr
      · show (s:ℝ≥0∞) + ((r - s : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞)
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hsr]
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨s + u, ?_, ?_⟩
      · show Y (s + u) < a
        rw [hAfter]; exact hu
      · show ((s + u : ℝ≥0) : ℝ≥0∞) = (s:ℝ≥0∞) + (u : ℝ≥0∞)
        rw [ENNReal.coe_add]
  show sInf _ = _ + sInf _
  rw [key]
  exact (sInf_image (f := fun x : ℝ≥0∞ => (s:ℝ≥0∞) + x)).trans ENNReal.add_sInf.symm
