-- Prove2me | solution 1 for Kyprianou.Ch01.reverseLampertiMarkedRestartNullMeasurable
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:44:11.052742+00:00
-- url     : https://prove2.me/submissions/6357b3a7-82c9-4af8-855e-3ce8bffe56bb

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace NMCE
def B2 : Type := Bool
instance mB2 : MeasurableSpace B2 := ⊥
def tt : B2 := (true : Bool)
def ff : B2 := (false : Bool)
end NMCE

open NMCE in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (arrival marks : ℕ → Ω → ℝ)
    (y : ℕ) (t : ℝ≥0) (k j : ℕ),
    NullMeasurableSet {ω |
        marks 0 ω = (j : ℝ) - 1 ∧
        (compoundPoissonToBranching
          (integerCompoundPoisson
            ((y - 1) + j)
            (fun n w => arrival (n + 1) w)
            (fun n w => marks (n + 1) w))
          (Real.toNNReal
            ((t : ℝ) - ProbabilityTheory.arrival arrival 0 ω / (y : ℝ)))
          ω).toNat = k ∧
        ¬ ((y : ℝ) * (t : ℝ) < ProbabilityTheory.arrival arrival 0 ω)} Q) := by
  intro h
  classical
  let Ω := ULift.{0} B2
  have hmeas : ∀ s : Set Ω, MeasurableSet s → s = ∅ ∨ s = univ := by
    intro s hs
    have hT : MeasurableSet[mB2] (ULift.up ⁻¹' s : Set B2) := hs
    rcases (MeasurableSpace.measurableSet_bot_iff (s := (ULift.up ⁻¹' s : Set B2))).mp hT with h' | h'
    · left
      ext ω
      simp only [mem_empty_iff_false, iff_false]
      intro hω
      have : ω.down ∈ (ULift.up ⁻¹' s : Set B2) := hω
      rw [h'] at this; exact this
    · right
      ext ω
      simp only [mem_univ, iff_true]
      have : ω.down ∈ (ULift.up ⁻¹' s : Set B2) := by rw [h']; trivial
      exact this
  let ω0 : Ω := ULift.up tt
  let Q : Measure Ω := Measure.dirac ω0
  let arr : ℕ → Ω → ℝ := fun _ _ => 0
  let mk : ℕ → Ω → ℝ := fun n ω => if n = 0 then (if ω = ω0 then (0 : ℝ) - 1 else 0) else 0
  let mid : Ω → ℕ := fun ω => (compoundPoissonToBranching
          (integerCompoundPoisson ((1 - 1) + 0) (fun n w => arr (n + 1) w) (fun n w => mk (n + 1) w))
          (Real.toNNReal (((0 : ℝ≥0) : ℝ) - ProbabilityTheory.arrival arr 0 ω / ((1 : ℕ) : ℝ))) ω).toNat
  have hN := @h Ω _ Q _ arr mk 1 0 (mid ω0) 0
  have hS : {ω : Ω | mk 0 ω = ((0 : ℕ) : ℝ) - 1 ∧
        (compoundPoissonToBranching
          (integerCompoundPoisson ((1 - 1) + 0) (fun n w => arr (n + 1) w) (fun n w => mk (n + 1) w))
          (Real.toNNReal (((0 : ℝ≥0) : ℝ) - ProbabilityTheory.arrival arr 0 ω / ((1 : ℕ) : ℝ))) ω).toNat
            = mid ω0 ∧
        ¬ (((1 : ℕ) : ℝ) * ((0 : ℝ≥0) : ℝ) < ProbabilityTheory.arrival arr 0 ω)} = {ω0} := by
    ext ω
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨h1, -, -⟩
      by_contra hne
      simp only [mk, if_true, hne, if_false] at h1
      norm_num at h1
    · rintro rfl
      refine ⟨by simp [mk], rfl, ?_⟩
      simp [ProbabilityTheory.arrival, arr]
  rw [hS] at hN
  obtain ⟨s, hs, hsm, hae⟩ := hN.exists_measurable_subset_ae_eq
  rcases hmeas s hsm with rfl | rfl
  · have h1 : Q {ω0} = 1 := Measure.dirac_apply_of_mem rfl
    have h2 := measure_congr hae
    rw [measure_empty, h1] at h2
    exact zero_ne_one h2
  · have hf : (ULift.up ff : Ω) ∈ ({ω0} : Set Ω) := hs (mem_univ _)
    simp only [mem_singleton_iff, ω0, ULift.up.injEq] at hf
    exact Bool.false_ne_true hf
