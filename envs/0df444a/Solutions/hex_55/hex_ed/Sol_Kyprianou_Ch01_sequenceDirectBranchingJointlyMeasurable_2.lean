-- Prove2me | solution 2 for Kyprianou.Ch01.sequenceDirectBranchingJointlyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:41:35.625732+00:00
-- url     : https://prove2.me/submissions/0d9c1791-083d-4722-bb8a-66818c549be2

import Theorems.hex_4d.hex_2e.Thm_Kyprianou_Ch01_sequenceIntegerWalkJointlyMeasurable
import Theorems.hex_00.hex_72.Thm_Kyprianou_Ch01_firstNegativePassageMeasurable_of_rightContinuous
import Theorems.hex_52.hex_e6.Thm_Kyprianou_Ch01_evalIntegerWalkAtWithTopTime
import Theorems.hex_1c.hex_59.Thm_Kyprianou_Ch01_inverseReciprocalOccupationJointlyMeasurable
import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
open MeasureTheory ProbabilityTheory Kyprianou.Ch01
open scoped NNReal ENNReal
set_option autoImplicit false

open Filter Set Topology
open scoped NNReal
private theorem seqCount_locally (T : ℕ → ℝ) (t : ℝ≥0) :
    ∀ᶠ s : ℝ≥0 in 𝓝[Set.Ici t] t,
      sInf {i : ℕ | (s:ℝ) < T i} = sInf {i : ℕ | (t:ℝ) < T i} := by
  classical
  by_cases h : ∃ n, (t:ℝ) < T n
  · let n := sInf {i : ℕ | (t:ℝ) < T i}
    have hn : (t:ℝ) < T n := Nat.sInf_mem h
    have near : ∀ᶠ s : ℝ≥0 in 𝓝[Set.Ici t] t, (s:ℝ) < T n :=
      (NNReal.continuous_coe.continuousWithinAt.tendsto).eventually (Iio_mem_nhds hn)
    filter_upwards [near, self_mem_nhdsWithin] with s hs hts
    apply le_antisymm (Nat.sInf_le (show n ∈ {i : ℕ | (s:ℝ) < T i} from hs))
    have hnon : ({i : ℕ | (s:ℝ) < T i} : Set ℕ).Nonempty := ⟨n, hs⟩
    have hx : (s:ℝ) < T (sInf {i : ℕ | (s:ℝ) < T i}) := Nat.sInf_mem hnon
    exact Nat.sInf_le (show (t:ℝ) < _ from lt_of_le_of_lt (show (t:ℝ) ≤ s from hts) hx)
  · filter_upwards [self_mem_nhdsWithin] with s hts
    have emp (v : ℝ≥0) (hv : t ≤ v) : {i : ℕ | (v:ℝ) < T i} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun i hi => h ⟨i, lt_of_le_of_lt (show (t:ℝ) ≤ v from hv) hi⟩
    rw [emp s hts, emp t le_rfl]

attribute [local irreducible] inverseReciprocalOccupation reciprocalOccupation firstNegativePassage
set_option maxHeartbeats 400000
theorem solution
    (z : ℕ) :
    Measurable
      (fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℝ≥0 =>
        compoundPoissonToBranching
          (integerCompoundPoisson z
            (fun n (σ : (ℕ → ℝ) × (ℕ → ℝ)) => σ.1 n)
            (fun n (σ : (ℕ → ℝ) × (ℕ → ℝ)) => σ.2 n))
          p.2 p.1) := by
  let S := (ℕ → ℝ) × (ℕ → ℝ)
  let X : ℝ≥0 → S → ℤ := integerCompoundPoisson z (fun n σ => σ.1 n) (fun n σ => σ.2 n)
  have hX : Measurable (fun p : S × ℝ≥0 => X p.2 p.1) := sequenceIntegerWalkJointlyMeasurable z
  have hsec (t : ℝ≥0) : Measurable (X t) :=
    hX.comp (show Measurable (fun w : S => (w,t)) from measurable_id.prodMk measurable_const)
  have hright (w : S) (t : ℝ≥0) : ContinuousWithinAt (fun s => X s w) (Set.Ici t) t := by
    refine (continuousWithinAt_const (b := X t w)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [seqCount_locally (fun n => ProbabilityTheory.arrival (fun j (σ : S) => σ.1 j) n w) t] with s he
    unfold X integerCompoundPoisson ProbabilityTheory.compoundPoisson ProbabilityTheory.piecewisePath ProbabilityTheory.jumpCount
    simp only [zero_mul, he]
  have hstop : Measurable (fun w : S => firstNegativePassage X w) :=
    firstNegativePassageMeasurable_of_rightContinuous X hsec hright
  have hi := inverseReciprocalOccupationJointlyMeasurable X hX
  change Measurable (fun p : S × ℝ≥0 => match min (inverseReciprocalOccupation X p.2 p.1) (firstNegativePassage X p.1) with | none => (0 : ℤ) | some s => X s p.1)
  have hs : Measurable (fun p : S × ℝ≥0 => firstNegativePassage X p.1) := hstop.comp measurable_fst
  exact evalIntegerWalkAtWithTopTime X hX _ (hi.min hs)
