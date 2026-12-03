-- Prove2me | solution 1 for markedClockCountableRightEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:50:47.527044+00:00
-- url     : https://prove2.me/submissions/b1117ed6-2b26-4f21-bff3-ad8610d927e5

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
theorem solution :
    ∃ D : Set NNReal, D.Countable ∧
      ∃ E : (D → ℝ) × NNReal → ℝ, Measurable E ∧
        ∀ x : NNReal → ℝ, (∀ t, ContinuousWithinAt x (Set.Ici t) t) →
        ∀ t, E ((fun d : D => x d), t) = x t := by
  let F : Filtration NNReal (inferInstance : MeasurableSpace NNReal) :=
    ⟨fun _ => inferInstance, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  let τ : NNReal → WithTop NNReal := fun t => (t : WithTop NNReal)
  have hTau : IsStoppingTime F τ := by
    intro s
    change MeasurableSet {t : NNReal | (t : WithTop NNReal) ≤ (s : WithTop NNReal)}
    convert (measurableSet_Iic : MeasurableSet (Set.Iic s)) using 1
    ext t
    exact WithTop.coe_le_coe
  obtain ⟨T, hCount, hFib, _, hT⟩ := Kyprianou.Ch03.strongMarkovExtendedUpperGridV1 F τ hTau id (fun _ _ => rfl)
  let D : Set NNReal := ⋃ n, Set.range (T n)
  have hD : D.Countable := Set.countable_iUnion fun n => hCount n
  letI : Countable D := hD.to_subtype
  let G : Nat → NNReal → D :=
    fun n t => ⟨T n t, Set.mem_iUnion.mpr ⟨n, ⟨t,rfl⟩⟩⟩
  have hG (n : Nat) (s : D) : MeasurableSet {t : NNReal | G n t = s} := by
    have hh := hFib n (s : NNReal)
    change MeasurableSet ({w : NNReal | τ w ≠ ⊤} ∩ {w | T n w = (s : NNReal)}) at hh
    have he : {t : NNReal | G n t = s} =
        {t : NNReal | τ t ≠ ⊤} ∩ {t | T n t = (s : NNReal)} := by
      ext t
      change G n t = s ↔ τ t ≠ ⊤ ∧ T n t = (s : NNReal)
      have ht : τ t ≠ ⊤ := WithTop.coe_ne_top
      constructor
      · intro hh'
        exact ⟨ht, congrArg Subtype.val hh'⟩
      · exact fun hh' => Subtype.ext hh'.2
    rw [he]
    exact hh
  let H : Nat → ((D → ℝ) × NNReal) → ℝ := fun n w => w.1 (G n w.2)
  have hH (n : Nat) : Measurable (H n) := by
    exact Kyprianou.Ch03.strongMarkovCountableFibreMeasurableV1 (fun w : (D → ℝ) × NNReal => G n w.2)
      (Set.to_countable _) (fun i => measurable_snd (hG n i))
      (fun i w => w.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst)
  let E : (D → ℝ) × NNReal → ℝ := fun w => limsup (fun n => H n w) atTop
  refine ⟨D, hD, E, Measurable.limsup hH, ?_⟩
  intro x hx t
  obtain ⟨hAbove, hlim⟩ := hT t (show τ t ≠ ⊤ from WithTop.coe_ne_top)
  have hh : Tendsto (fun n => T n t) atTop (nhdsWithin t (Set.Ici t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hAbove⟩
  exact ((hx t).tendsto.comp hh).limsup_eq
