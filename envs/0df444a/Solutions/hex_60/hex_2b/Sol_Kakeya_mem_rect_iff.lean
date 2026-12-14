-- Prove2me | solution 1 for Kakeya.mem_rect_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:52:13.279545+00:00
-- url     : https://prove2.me/submissions/032e884f-5de3-4e8e-8fd7-35da3b6a9f55

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya


lemma solution (h : ℝ) (v : Fin 2 → ℝ) :
    v ∈ rect h ↔ |v 0| ≤ 1 / 2 ∧ |v 1| ≤ h := by
  rw [rect, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨abs_le.mpr ⟨by simpa using h1 0, by simpa using h2 0⟩,
      abs_le.mpr ⟨by simpa using h1 1, by simpa using h2 1⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using (abs_le.mp h1).1
      · simpa using (abs_le.mp h2).1
    · fin_cases i
      · simpa using (abs_le.mp h1).2
      · simpa using (abs_le.mp h2).2
