-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.fixedTimeLevyInfimumReflectionReversalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:33:15.996721+00:00
-- url     : https://prove2.me/submissions/17b68461-3f3a-44d9-923b-3804db0feb69

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_8a.hex_c9.Thm_Kyprianou_Ch03_rawReversalFiniteCylinderV1
import Theorems.hex_2b.hex_ac.Thm_Kyprianou_Ch08_StageB_rightContinuousBoundFromDenseSamplesAndTerminalV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hXm : ∀ t, Measurable (X t))
    (hRc : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t)
    (T : ℝ≥0) (hT : 0 < T) (y : ℝ) :
    P {ω | ∀ s : ℝ≥0, s ≤ T → X T ω - X s ω ≤ y} =
      P {ω | ∀ s : ℝ≥0, s ≤ T → X s ω ≤ y} := by
  classical
  let S := {s : ℝ≥0 // s ≤ T}
  let z : S := ⟨0, zero_le⟩
  let b : S := ⟨T, le_rfl⟩
  let rev (s : S) : S := ⟨T-s.1, tsub_le_self⟩
  have hRev (s : S) : (T : ℝ≥0) - (rev s).1 = s.1 := tsub_tsub_cancel_of_le s.2
  letI : Nonempty S := ⟨z⟩
  let d := TopologicalSpace.denseSeq S
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let J (n : ℕ) : Finset S := {z,b} ∪ ((Finset.range n).image d ∪ (Finset.range n).image (rev ∘ d))
  have hdJn (n : ℕ) : d n ∈ J (n+1) := by
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
  have hrJn (n : ℕ) : rev (d n) ∈ J (n+1) := by
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩
  have hJm : Monotone J := by
    intro n m hnm
    exact Finset.union_subset_union Subset.rfl
      (Finset.union_subset_union (Finset.image_subset_image (Finset.range_mono hnm))
        (Finset.image_subset_image (Finset.range_mono hnm)))
  let L (n : ℕ) : Set Ω := {ω | ∀ s ∈ J n, X T ω - X (T-s.1) ω ≤ y}
  let R (n : ℕ) : Set Ω := {ω | ∀ s ∈ J n, X s.1 ω ≤ y}
  have hLm (n : ℕ) : MeasurableSet (L n) := by
    rw [show L n = ⋂ s ∈ (↑(J n) : Set S), {ω | X T ω - X (T-s.1) ω ≤ y} by
      ext ω
      simp [L]]
    exact MeasurableSet.biInter (J n).countable_toSet (fun s _ =>
      measurableSet_le ((hXm T).sub (hXm (T-s.1))) measurable_const)
  have hRm (n : ℕ) : MeasurableSet (R n) := by
    rw [show R n = ⋂ s ∈ (↑(J n) : Set S), {ω | X s.1 ω ≤ y} by
      ext ω
      simp [R]]
    exact MeasurableSet.biInter (J n).countable_toSet (fun s _ =>
      measurableSet_le (hXm s.1) measurable_const)
  have hLaw (n : ℕ) : P (L n) = P (R n) := by
    have h := Kyprianou.Ch03.rawReversalFiniteCylinderV1 P X hX T hT (J n)
      (fun _ => Ici (-y)) (fun _ _ => measurableSet_Ici)
    have hL : ((fun ω : Ω => fun s : S => X (T-s.1) ω - X T ω) ⁻¹'
        Set.pi (J n : Set S) (fun _ => Ici (-y))) = L n := by
      ext ω
      simp only [mem_preimage, Set.mem_pi, mem_Ici, L, mem_ofPred_eq, Finset.mem_coe]
      constructor
      · intro hh s hs
        linarith only [hh s hs]
      · intro hh s hs
        linarith only [hh s hs]
    have hR : ((fun ω : Ω => fun s : S => -(X s.1 ω)) ⁻¹'
        Set.pi (J n : Set S) (fun _ => Ici (-y))) = R n := by
      ext ω
      simp only [mem_preimage, Set.mem_pi, mem_Ici, R, mem_ofPred_eq, Finset.mem_coe, neg_le_neg_iff]
    rwa [hL, hR] at h
  have hLall : {ω | ∀ s : ℝ≥0, s ≤ T → X T ω - X s ω ≤ y} = ⋂ n, L n := by
    ext ω
    simp only [mem_iInter, L, mem_ofPred_eq]
    constructor
    · intro h n s hs
      exact h _ tsub_le_self
    · intro h s hs
      have hSamples (n : ℕ) : X T ω - X (d n).1 ω ≤ y := by
        simpa only [hRev] using h (n+1) (rev (d n)) (hrJn n)
      have hb : X T ω - X T ω ≤ y := by
        have hz : z ∈ J 0 := by simp [J]
        simpa only [z, tsub_zero] using h 0 z hz
      exact rightContinuousBoundFromDenseSamplesAndTerminalV1 T d hd (fun t => X T ω - X t ω)
        (fun t => continuousWithinAt_const.sub (hRc ω t)) y hSamples hb s hs
  have hRall : {ω | ∀ s : ℝ≥0, s ≤ T → X s ω ≤ y} = ⋂ n, R n := by
    ext ω
    simp only [mem_iInter, R, mem_ofPred_eq]
    constructor
    · intro h n s _
      exact h s.1 s.2
    · intro h s hs
      have hb : X T ω ≤ y := by
        have hmem : b ∈ J 0 := by simp [J]
        exact h 0 b hmem
      exact rightContinuousBoundFromDenseSamplesAndTerminalV1 T d hd (fun t => X t ω)
        (hRc ω) y (fun n => h (n+1) (d n) (hdJn n)) hb s hs
  have hanL : Antitone L := fun _ _ hnm _ hh s hs => hh s (hJm hnm hs)
  have hanR : Antitone R := fun _ _ hnm _ hh s hs => hh s (hJm hnm hs)
  rw [hLall, hRall,
    hanL.measure_iInter (fun n => (hLm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
    hanR.measure_iInter (fun n => (hRm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  simp only [hLaw]
