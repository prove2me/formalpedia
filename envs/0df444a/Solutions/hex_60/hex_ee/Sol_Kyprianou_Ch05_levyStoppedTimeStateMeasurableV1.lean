-- Prove2me | solution 1 for Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:31:50.411186+00:00
-- url     : https://prove2.me/submissions/85be4943-5db5-41aa-b7a4-660ceb15abb8

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_c4.hex_22.Thm_Kyprianou_Ch03_reflectionStoppedCutOfAdaptedRightAEV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Patch the stopped value to zero on the infinite-stop event and retain the finite time otherwise. The stopped coordinate cuts are measurable at each deterministic time; a countable union of cuts gives measurability in the stopped sigma algebra. Pair with the measurable stopped clock. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    Measurable[hτ.measurableSpace]
      (fun w => ((τ w).untopD 0,
        if τ w = ⊤ then 0 else X ((τ w).untopD 0) w)) := by
  classical
  let s : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  have hs (w : Ω) (hw : τ w ≠ ⊤) : τ w = (s w : WithTop ℝ≥0) := by
    cases h : τ w with
    | top => exact (hw h).elim
    | coe t =>
      change (t : WithTop ℝ≥0) = (((τ w).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [h]
      rfl
  have hrc : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun u => X u w) (Ici t) t := by
    filter_upwards [hX.cadlag_ae] with w hw t using (hw t).1
  have hcut := Kyprianou.Ch03.reflectionStoppedCutOfAdaptedRightAEV1 P X F hF X
    (Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P X F hF) hrc τ hτ s hs
  let V : Ω → ℝ := fun w => if τ w = ⊤ then 0 else X (s w) w
  have hv : Measurable[hτ.measurableSpace] V := by
    intro A hA
    have hc (t : ℝ≥0) :
        V ⁻¹' A ∩ {w | τ w ≤ (t : WithTop ℝ≥0)} =
          {w | X (s w) w ∈ A} ∩ {w | τ w ≤ (t : WithTop ℝ≥0)} := by
      ext w
      constructor <;> rintro ⟨hw, ht⟩
      · exact ⟨by simpa [V, ne_of_lt (lt_of_le_of_lt ht (WithTop.coe_lt_top t))] using hw, ht⟩
      · exact ⟨by simpa [V, ne_of_lt (lt_of_le_of_lt ht (WithTop.coe_lt_top t))] using hw, ht⟩
    refine (hτ.measurableSet _).2 ⟨?_, fun t => ?_⟩
    · have hu : V ⁻¹' A = (⋃ n : ℕ,
          V ⁻¹' A ∩ {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ∪
          (if 0 ∈ A then {w | τ w = ⊤} else ∅) := by
        ext w
        by_cases ht : τ w = ⊤
        · simp [V, ht]
        · obtain ⟨n, hn⟩ := exists_nat_ge (s w)
          have hle : τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
            rw [hs w ht]
            exact WithTop.coe_le_coe.mpr hn
          constructor
          · intro hw
            exact Or.inl (mem_iUnion.mpr ⟨n, hw, hle⟩)
          · rintro (hw | hw)
            · obtain ⟨k, hk, _⟩ := mem_iUnion.mp hw
              exact hk
            · split_ifs at hw
              · exact (ht hw).elim
              · exact hw.elim
      rw [hu]
      have hU : MeasurableSet[⨆ t, F t] (⋃ n : ℕ,
          V ⁻¹' A ∩ {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) :=
        MeasurableSet.iUnion (fun n => le_iSup F (n : ℝ≥0) _
          (by rw [hc]; exact hcut A hA _))
      have hTop : MeasurableSet[⨆ t, F t] (if 0 ∈ A then {w | τ w = ⊤} else ∅) := by
        split_ifs
        · exact hτ.measurableSet_eq_top'
        · exact @MeasurableSet.empty Ω (⨆ t, F t)
      exact hU.union hTop
    · rw [hc]
      exact hcut A hA t
  exact (hτ.measurable.untopD 0).prodMk hv

