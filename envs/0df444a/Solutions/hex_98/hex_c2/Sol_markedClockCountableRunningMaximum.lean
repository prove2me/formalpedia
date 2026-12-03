-- Prove2me | solution 1 for markedClockCountableRunningMaximum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:50:37.395722+00:00
-- url     : https://prove2.me/submissions/bbc0abb4-6133-4980-91a5-3bae382b5f3d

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
    (D : Set NNReal) (E : (D → ℝ) × NNReal → ℝ) (hE : Measurable E)
    (hEval : ∀ x : NNReal → ℝ, (∀ t, ContinuousWithinAt x (Set.Ici t) t) → ∀ t,
      E ((fun d : D => x d), t) = x t)
    (d : Nat → NNReal) (hD : DenseRange d) (h0 : d 0 = 0) :
    ∃ M : (D → ℝ) × NNReal → ℝ, Measurable M ∧
    ∀ x : NNReal → ℝ, (∀ t, ContinuousWithinAt x (Set.Ici t) t) →
      ∀ t, BddAbove (x '' Set.Icc 0 t) →
      M ((fun a : D => x a),t) = sSup (x '' Set.Icc 0 t) := by
  classical
  let G : Nat → ((D → ℝ) × NNReal) → ℝ := fun j w =>
    if d j ≤ w.2 then E (w.1,d j) else E w
  let M : (D → ℝ) × NNReal → ℝ := fun w => max (⨆ j, G j w) (E w)
  have hG (j : Nat) : Measurable (G j) := by
    have hA : MeasurableSet {w : (D → ℝ) × NNReal | d j ≤ w.2} :=
      measurableSet_le (measurable_const : Measurable (fun _ : (D → ℝ) × NNReal => d j))
        (measurable_snd : Measurable (fun w : (D → ℝ) × NNReal => w.2))
    exact (hE.comp (measurable_fst.prodMk measurable_const)).piecewise hA hE
  refine ⟨M, (Measurable.iSup hG).max hE, ?_⟩
  intro x hx t hb
  let w : (D → ℝ) × NNReal := ((fun a : D => x a), t)
  let S := Set.range d
  let I := {u : NNReal // u ∈ S ∧ u ≤ t}
  have hbG : BddAbove (Set.range fun j => G j w) := by
    obtain ⟨b,hb⟩ := hb
    refine ⟨b, ?_⟩
    rintro _ ⟨j,rfl⟩
    by_cases hj : d j ≤ t
    · simp only [G,w,hj,if_true,hEval x hx]
      exact hb ⟨d j,⟨zero_le,hj⟩,rfl⟩
    · simp only [G,w,hj,if_false,hEval x hx]
      exact hb ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  have hboundG (j : Nat) : G j w ≤ sSup (x '' Set.Icc 0 t) := by
    by_cases hj : d j ≤ t
    · simp only [G,w,hj,if_true,hEval x hx]
      exact le_csSup hb ⟨d j,⟨zero_le,hj⟩,rfl⟩
    · simp only [G,w,hj,if_false,hEval x hx]
      exact le_csSup hb ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  have h0S : (0 : NNReal) ∈ S := ⟨0,h0⟩
  letI : Nonempty I := ⟨⟨0,h0S,zero_le⟩⟩
  change M w = _
  apply le_antisymm
  · change max (⨆ j, G j w) (E w) ≤ _
    refine max_le (ciSup_le hboundG) ?_
    simpa only [w,hEval x hx] using (le_csSup hb ⟨t,⟨zero_le,le_rfl⟩,rfl⟩ :
      x t ≤ sSup (x '' Set.Icc 0 t))
  · have he : sSup (x '' Set.Icc 0 t) = max (⨆ u : I, x u.1) (x t) := by
      rw [Set.image_eq_range]
      exact AvramDividend.Classical.dense_timeSup_with_endpoint x hx S hD h0S t
        (by simpa only [Set.image_eq_range] using hb)
    rw [he]
    apply max_le
    · apply ciSup_le
      intro u
      obtain ⟨j,hj⟩ := u.2.1
      have hu : G j w = x u.1 := by
        simp only [G,w,hj,u.2.2,if_true,hEval x hx]
      exact le_trans (hu.symm ▸ le_ciSup hbG j) (le_max_left _ _)
    · simpa only [M,w,hEval x hx] using
        (le_max_right (⨆ j, G j w) (E w))
