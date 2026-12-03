-- Prove2me | solution 1 for markedClockStoppedJointLawFromDeterministic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:50:36.645194+00:00
-- url     : https://prove2.me/submissions/d9eac7e7-ec0a-4968-8c18-e7921166dad5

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
    {Omega I : Type} [MeasurableSpace Omega]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (Y : NNReal → Omega → (I → ℝ)) (hY : ∀ s, Measurable (Y s))
    (hRight : ∀ᵐ w ∂Q, ∀ (s : NNReal) (i : I),
      ContinuousWithinAt (fun t => Y t w i) (Set.Ici s) s)
    (ν : Measure (I → ℝ))
    (hDet : ∀ (s : NNReal) (B : Set Omega), MeasurableSet[F s] B →
      Measure.map (Y s) (Q.restrict B) = Q B • ν)
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (finiteTime : Omega → NNReal)
    (hFiniteTime : ∀ w, tau w ≠ ⊤ → tau w = (finiteTime w : WithTop NNReal)) :
    AEMeasurable (fun w => Y (finiteTime w) w) (Q.restrict {w | tau w ≠ ⊤}) ∧
    ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
      (B ∩ {w : Omega | tau w ≤ (s : WithTop NNReal)})) →
      Measure.map (fun w => Y (finiteTime w) w)
        (Q.restrict (B ∩ {w : Omega | tau w ≠ ⊤})) =
      Q (B ∩ {w : Omega | tau w ≠ ⊤}) • ν := by
  have markedClockCountableGridJointLaw
      {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
      (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
      (finiteTime : Omega → NNReal)
      (hFiniteTime : ∀ w, tau w ≠ ⊤ → tau w = (finiteTime w : WithTop NNReal))
      (Q : Measure Omega) [IsProbabilityMeasure Q]
      (Y : NNReal → Omega → E) (hY : ∀ s, Measurable (Y s))
      (ν : Measure E)
      (hDet : ∀ (s : NNReal) (B : Set Omega), MeasurableSet[F s] B →
        Measure.map (Y s) (Q.restrict B) = Q B • ν)
      (T : Omega → NNReal) (hCount : Countable (Set.range T))
      (hFib : ∀ s, MeasurableSet[F s]
        ({w : Omega | tau w ≠ ⊤} ∩ {w | T w = s}))
      (hZero : ∀ w, tau w = ⊤ → T w = 0)
      (hAbove : ∀ w, tau w ≠ ⊤ → finiteTime w ≤ T w) :
      Measurable (fun w : Omega => Y (T w) w) ∧
      ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
        (B ∩ {w : Omega | tau w ≤ (s : WithTop NNReal)})) →
        Measure.map (fun w => Y (T w) w) (Q.restrict (B ∩ {w : Omega | tau w ≠ ⊤})) =
        Q (B ∩ {w : Omega | tau w ≠ ⊤}) • ν := by
    classical
    let D : Set Omega := {w | tau w ≠ ⊤}
    have hD : MeasurableSet D := by
      simpa [D] using Kyprianou.Ch03.strongMarkovFiniteStoppedEventMeasV1 F tau hTau Set.univ
        (fun s => by simpa using hTau s)
    have hF (s : NNReal) : MeasurableSet {w | T w = s} := by
      have hf := F.le s _ (hFib s)
      by_cases hs : s = 0
      · subst s
        convert hf.union hD.compl using 1
        ext w
        by_cases hw : tau w = ⊤
        · simp [D, hw, hZero w hw]
        · simp [D, hw]
      · convert hf using 1
        ext w
        by_cases hw : tau w = ⊤
        · simp [D, hw, hZero w hw, Ne.symm hs]
        · simp [D, hw]
    have hz := Kyprianou.Ch03.strongMarkovCountableFibreMeasurableV1 T hCount hF Y hY
    refine ⟨hz, ?_⟩
    intro B hB
    have hBD := Kyprianou.Ch03.strongMarkovFiniteStoppedEventMeasV1 F tau hTau B hB
    have hb (s : NNReal) : MeasurableSet[F s] ((B ∩ D) ∩ {w | T w = s}) := by
      convert (hB s).inter (hFib s) using 1
      ext w
      change (w ∈ B ∧ tau w ≠ ⊤) ∧ T w = s ↔
        (w ∈ B ∧ tau w ≤ (s : WithTop NNReal)) ∧ (tau w ≠ ⊤ ∧ T w = s)
      constructor
      · rintro ⟨⟨hw, hd⟩, ht⟩
        refine ⟨⟨hw, ?_⟩, hd, ht⟩
        rw [hFiniteTime w hd, WithTop.coe_le_coe, ← ht]
        exact hAbove w hd
      · rintro ⟨⟨hw, _⟩, hd, ht⟩
        exact ⟨⟨hw, hd⟩, ht⟩
    exact Kyprianou.Ch03.strongMarkovCountableFibreFactorV1 Q (B ∩ D) hBD T hCount Y
      (fun w => Y (T w) w) ν hz (fun _ => rfl) (fun s => F.le s _ (hb s))
      (fun s => hDet s _ (hb s))
  have markedClockCommonCoordinateLimitMeas
      {Omega I : Type} [MeasurableSpace Omega]
      (mu : Measure Omega)
      (Y : ℕ → Omega → (I → Real)) (Z : Omega → (I → Real))
      (hMeas : ∀ n, Measurable (Y n))
      (hLimit : ∀ᵐ w ∂mu, ∀ u : I,
        Tendsto (fun n => Y n w u) atTop (nhds (Z w u))) :
      AEMeasurable Z mu := by
    classical
    obtain ⟨N, hSub, hN, hNull⟩ := exists_measurable_superset_of_null (ae_iff.mp hLimit)
    let W : Omega → (I → ℝ) := fun w => if w ∈ N then 0 else Z w
    have hEq : W =ᵐ[mu] Z := by
      have hOutside : ∀ᵐ w ∂mu, w ∉ N := by
        rw [ae_iff]
        simpa using hNull
      filter_upwards [hOutside] with w hw
      simp [W, hw]
    have hW : Measurable W := by
      apply measurable_pi_iff.mpr
      intro u
      let g : ℕ → Omega → ℝ := fun n w => if w ∈ N then 0 else Y n w u
      apply measurable_of_tendsto_metrizable (f := g)
      · intro n
        exact measurable_const.piecewise hN ((measurable_pi_apply u).comp (hMeas n))
      · apply tendsto_pi_nhds.mpr
        intro w
        by_cases hw : w ∈ N
        · simpa [g, W, hw] using (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
        · have hgood : ∀ u : I, Tendsto (fun n => Y n w u) atTop (nhds (Z w u)) :=
            not_not.mp (fun hn => hw (hSub hn))
          simpa [g, W, hw] using hgood u
    exact hW.aemeasurable.congr hEq
  have markedClockCommonCoordinatePathLaw
      {Omega I : Type} [MeasurableSpace Omega]
      (mu : Measure Omega) [IsFiniteMeasure mu]
      (Y : ℕ → Omega → (I → Real)) (Z : Omega → (I → Real))
      (nu : Measure (I → Real))
      (hMeas : ∀ n, Measurable (Y n))
      (hLaw : ∀ n, Measure.map (Y n) mu = nu)
      (hLimit : ∀ᵐ w ∂mu, ∀ u : I,
        Tendsto (fun n => Y n w u) atTop (nhds (Z w u))) :
      AEMeasurable Z mu ∧ Measure.map Z mu = nu := by
    classical
    have hZ := markedClockCommonCoordinateLimitMeas mu Y Z hMeas hLimit
    refine ⟨hZ, ?_⟩
    let W := hZ.mk Z
    have hW : Measurable W := hZ.measurable_mk
    have he : Z =ᵐ[mu] W := hZ.ae_eq_mk
    rw [Measure.map_congr he, ← hLaw 0]
    have hh : Measure.map W mu = (1 : ℝ≥0∞) • Measure.map (Y 0) mu := by
      apply AvramDividend.Classical.scaled_piPathMeasure_eq_of_finite_pushforwards
        W (Y 0) hW (hMeas 0) 1 (measure_ne_top _ _)
      intro J
      simp only [one_smul]
      let proj : (I → ℝ) → (J → ℝ) := fun y j => y j
      have hp : Measurable proj := measurable_pi_iff.mpr (fun j => measurable_pi_apply (j : I))
      change Measure.map (proj ∘ W) mu = Measure.map (proj ∘ Y 0) mu
      apply Kyprianou.Ch03.strongMarkovFiniteVectorLawLimitV1 mu (fun n => proj ∘ Y n) (proj ∘ W)
        (fun n => hp.comp (hMeas n)) (hp.comp hW)
      · intro n
        rw [← Measure.map_map hp (hMeas n), ← Measure.map_map hp (hMeas 0), hLaw n, hLaw 0]
      · filter_upwards [hLimit, he] with w hw hEq
        apply tendsto_pi_nhds.mpr
        intro j
        simpa [Function.comp_def, proj, ← hEq] using hw (j : I)
    simpa using hh
  classical
  obtain ⟨T, hCount, hFib, hZero, hT⟩ :=
    Kyprianou.Ch03.strongMarkovExtendedUpperGridV1 F tau hTau finiteTime hFiniteTime
  let D : Set Omega := {w | tau w ≠ ⊤}
  let Z : Omega → (I → ℝ) := fun w => Y (finiteTime w) w
  let Y' : Nat → Omega → (I → ℝ) := fun n w => Y (T n w) w
  have hGrid := fun n => markedClockCountableGridJointLaw F tau hTau
    finiteTime hFiniteTime Q Y hY ν hDet (T n) (hCount n) (hFib n)
    (hZero n) (fun w hw => (hT w hw).1 n)
  have hAll : ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
      (B ∩ {w | tau w ≤ (s : WithTop NNReal)})) →
      AEMeasurable Z (Q.restrict (B ∩ D)) ∧
      Measure.map Z (Q.restrict (B ∩ D)) = Q (B ∩ D) • ν := by
    intro B hB
    have hBD := Kyprianou.Ch03.strongMarkovFiniteStoppedEventMeasV1 F tau hTau B hB
    apply markedClockCommonCoordinatePathLaw (Q.restrict (B ∩ D)) Y' Z
      (Q (B ∩ D) • ν) (fun n => (hGrid n).1) (fun n => (hGrid n).2 B hB)
    filter_upwards [ae_restrict_mem hBD, ae_mono Measure.restrict_le_self hRight] with w hw hwr i
    obtain ⟨hAbove, hlim⟩ := hT w hw.2
    have hm : Tendsto (fun n => T n w) atTop
        (nhdsWithin (finiteTime w) (Set.Ici (finiteTime w))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hAbove⟩
    exact (hwr (finiteTime w) i).tendsto.comp hm
  refine ⟨?_, fun B hB => (hAll B hB).2⟩
  simpa [D, Z] using (hAll Set.univ (fun s => by simpa using hTau s)).1
