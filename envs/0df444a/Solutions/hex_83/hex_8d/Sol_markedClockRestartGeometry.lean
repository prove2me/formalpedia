-- Prove2me | solution 1 for markedClockRestartGeometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:50:37.094131+00:00
-- url     : https://prove2.me/submissions/0fe6f8fc-a47e-4587-bcb1-879e0fdfdc7e

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_4d.hex_62.Thm_AvramDividend_Classical_piPathMeasure_eq_of_finite_cylinder_masses
import Theorems.hex_7d.hex_82.Thm_Kyprianou_Ch03_strongMarkovCountableFibreMeasurableV1
import Theorems.hex_08.hex_90.Thm_Kyprianou_Ch06_WorkerC_irregularMarkedSuffixGeneratorIndependenceWithExp
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.Stopping
import Theorems.hex_cb.hex_65.Thm_Kyprianou_Ch03_strongMarkovFiniteStoppedEventMeasV1
import Theorems.hex_88.hex_95.Thm_Kyprianou_Ch03_strongMarkovCountableFibreFactorV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Theorems.hex_0c.hex_23.Thm_Kyprianou_Ch03_strongMarkovFiniteVectorLawLimitV1
import Theorems.hex_a4.hex_f3.Thm_AvramDividend_Classical_scaled_piPathMeasure_eq_of_finite_pushforwards
import Theorems.hex_6f.hex_f8.Thm_Kyprianou_Ch03_strongMarkovExtendedUpperGridV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Theorems.hex_55.hex_14.Thm_MeasureTheory_AnalyticSet_nullMeasurableSet
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.Floor
import Theorems.hex_b0.hex_df.Thm_Kyprianou_Ch06_Bridges_runningMaximumTranslationAtContactV2
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.NNReal.Basic
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
theorem solution
    (x : NNReal → ℝ) (r : NNReal)
    (hx : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hb : ∀ t, BddAbove (x '' Set.Icc 0 t))
    (hr : x r = sSup (x '' Set.Icc 0 r))
    (hf : ∀ t, Set.Finite {v : NNReal | 0 < v ∧ v ≤ t ∧
      x v = sSup (x '' Set.Icc 0 v)}) :
    let y : NNReal → ℝ := fun t => x (r+t) - x r
    let S : (NNReal → ℝ) → NNReal → Set NNReal :=
      fun p t => {v | 0 < v ∧ v ≤ t ∧ p v = sSup (p '' Set.Icc 0 v)}
    (∀ t, ContinuousWithinAt y (Set.Ici t) t) ∧
    (∀ t, BddAbove (y '' Set.Icc 0 t)) ∧ (∀ t, (S y t).Finite) ∧
    (∀ t, ∀ᶠ u in nhdsWithin t (Set.Ici t), (S y u).ncard = (S y t).ncard) ∧
    (∀ t, (S x (r+t)).ncard = (S x r).ncard + (S y t).ncard) ∧
    (∀ t, sSup (y '' Set.Icc 0 t) - y t =
      sSup (x '' Set.Icc 0 (r+t)) - x (r+t)) := by
  let y : NNReal → ℝ := fun t => x (r+t) - x r
  let C (p : NNReal → ℝ) : Set NNReal := {v | p v = sSup (p '' Set.Icc 0 v)}
  let S (p : NNReal → ℝ) (t : NNReal) : Set NNReal :=
    {v | 0 < v ∧ v ≤ t ∧ p v = sSup (p '' Set.Icc 0 v)}
  have hS (p : NNReal → ℝ) (t : NNReal) : S p t = C p ∩ Set.Ioc 0 t := by
    ext v
    simp only [S,C,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Ioc]
    tauto
  have hm (t : NNReal) : sSup (x '' Set.Icc 0 (r+t)) = x r + sSup (y '' Set.Icc 0 t) :=
    Kyprianou.Ch06.Bridges.runningMaximumTranslationAtContactV2 (fun u (_ : Unit) => x u)
      () r hb hr t
  have hC (t : NNReal) : t ∈ C y ↔ r+t ∈ C x := by
    change y t = sSup (y '' Set.Icc 0 t) ↔ x (r+t) = sSup (x '' Set.Icc 0 (r+t))
    rw [hm]
    dsimp only [y]
    constructor <;> intro h <;> linarith
  have hY (t : NNReal) : ContinuousWithinAt y (Set.Ici t) t := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    exact (hx (r+t)).comp (continuousWithinAt_const.add continuousWithinAt_id)
      (fun u hu => add_le_add_right hu r)
  have hbY (t : NNReal) : BddAbove (y '' Set.Icc 0 t) := by
    obtain ⟨b,hb⟩ := hb (r+t)
    refine ⟨b - x r, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact sub_le_sub_right (hb ⟨r+u, ⟨zero_le, add_le_add_right hu.2 r⟩,rfl⟩) _
  have hfY (t : NNReal) : (S y t).Finite := by
    have hpre : S y t ⊆ (fun u : NNReal => r+u) ⁻¹' (S x (r+t)) := by
      intro u hu
      have h : (r+u) ∈ C x := (hC u).mp hu.2.2
      exact ⟨lt_of_le_of_lt zero_le (lt_add_of_pos_right r hu.1), add_le_add_right hu.2.1 r,h⟩
    exact ((hf (r+t)).preimage (by
      intro a _ b _ he
      exact add_left_cancel he)).subset hpre
  have hfinX (t : NNReal) : (C x ∩ Set.Ioc 0 t).Finite := hS x t ▸ hf t
  have hfinY (t : NNReal) : (C y ∩ Set.Ioc 0 t).Finite := hS y t ▸ hfY t
  have hh := Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C y) hfinY (fun _ => 0)
  have hloc : ∀ t : NNReal, ∀ᶠ u in nhdsWithin t (Set.Ici t), (S y u).ncard = (S y t).ncard := by
    intro t
    filter_upwards [hh.2.2.2.2 t] with u hu
    simpa only [hS] using hu.1
  have hAdd (t : NNReal) : (S x (r+t)).ncard = (S x r).ncard + (S y t).ncard := by
    have h := Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity (C x) hfinX r t
    have he : {u : NNReal | 0 < u ∧ u ≤ t ∧ r+u ∈ C x} = S y t := by
      ext u
      change (0 < u ∧ u ≤ t ∧ r+u ∈ C x) ↔ (0 < u ∧ u ≤ t ∧ u ∈ C y)
      rw [hC]
    rw [he] at h
    simpa only [hS x] using h
  refine ⟨hY,hbY,hfY,hloc,hAdd,?_⟩
  intro t
  rw [hm]
  dsimp only [y]
  ring
