-- Prove2me | solution 1 for Noba2021.Bridges.levyMeasureSigmaFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:46:15.648516+00:00
-- url     : https://prove2.me/submissions/db10937a-6636-4d09-af03-9217fdb0f9dc

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hν : IsLevyMeasure μ) : SigmaFinite μ := by
  let S (n : ℕ) := {z : ℝ | 1/((n:ℝ)+1) ≤ |z|} ∪ {0}
  refine Measure.sigmaFinite_of_countable (S := range S) (countable_range S) ?_ ?_
  · rintro _ ⟨n,rfl⟩
    have hh := measure_union_le (μ:=μ) {z : ℝ | 1/((n:ℝ)+1) ≤ |z|} {0}
    rw [hν.1,add_zero] at hh
    exact hh.trans_lt (hν.measure_setOf_abs_ge_lt_top (by positivity))
  · ext z
    simp only [sUnion_range,mem_iUnion,mem_univ,iff_true]
    by_cases hz : z=0
    · exact ⟨0,Or.inr hz⟩
    · have hp : 0 < |z| := abs_pos.mpr hz
      obtain ⟨n,hn⟩ := exists_nat_ge (1/|z|)
      refine ⟨n,Or.inl ?_⟩
      change 1/((n:ℝ)+1) ≤ |z|
      apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      have hh := (div_le_iff₀ hp).mp hn
      nlinarith
