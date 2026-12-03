-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.markedClockRegenerationFromDeterministicJointLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T21:51:18.714866+00:00
-- url     : https://prove2.me/submissions/b273ac38-f0cf-48ef-b225-71c13911a293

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
import Theorems.hex_f4.hex_27.Thm_markedClockStoppedEncodedLaw
import Theorems.hex_06.hex_52.Thm_markedClockCanonicalTriple
import Theorems.hex_83.hex_8d.Thm_markedClockRestartGeometry
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega), (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B → P {omega | omega ∈ B ∧ (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hirreg : IsIrregularFor P X 0 (Set.Ici 0))
    (lam : Real) (hl : 0 < lam)
    (Nmono : NNReal → Omega → Nat)
    (hNmeas : ∀ t, @Measurable Omega Nat (F t) inferInstance (Nmono t))
    (hNmono : ∀ w, Monotone (fun t => Nmono t w))
    (hNae : ∀ᵐ w ∂P, ∀ t : NNReal, Nmono t w = ((MaximumContactTimes X w) ∩ Set.Ioc 0 t).ncard)
    (hNloc : ∀ w t, ∀ᶠ u in nhdsWithin t (Set.Ici t), Nmono u w = Nmono t w)
    (OmegaExt : Type) (mExt : MeasurableSpace OmegaExt)
    (Q : Measure OmegaExt) (pi : OmegaExt → Omega)
    (marks : Nat → OmegaExt → NNReal)
    (hQprob : IsProbabilityMeasure Q) (hQcomp : Q.IsComplete)
    (hpi_meas : Measurable pi) (hpi_map : Measure.map pi Q = P)
    (hm_meas : ∀ i, Measurable (marks i))
    (hExp : ∀ (i : Nat) (t : NNReal), Q {z | t < marks i z} = ENNReal.ofReal (Real.exp (-lam * (t : Real))))
    (hIID : ∀ (k : Nat) (A : Fin k → Set NNReal), (∀ i, MeasurableSet (A i)) → Q {z | ∀ i : Fin k, marks i z ∈ A i} = ∏ i : Fin k, Q {z | marks i z ∈ A i})
    (hMarkPath : ∀ (k : Nat) (A : Fin k → Set NNReal) (B : Set Omega), (∀ i, MeasurableSet (A i)) → MeasurableSet B → Q {z | pi z ∈ B ∧ (∀ i : Fin k, marks i z ∈ A i)} = P B * Q {z | ∀ i : Fin k, marks i z ∈ A i})
    (hFin : ∀ᵐ omega ∂P, ∀ t : NNReal, Set.Finite {s : NNReal | 0 < s ∧ s ≤ t ∧ X s omega = runningMaximum X s omega})
    (Fext : NNReal → MeasurableSpace OmegaExt)
    (hExt : IsFiltration Fext ∧ IsRightContinuousFiltration Fext)
    (hNull : ∀ (t : NNReal) (B : Set OmegaExt), Q B = 0 → @MeasurableSet OmegaExt (Fext t) B)
    (hBase : ∀ (t : NNReal) (B : Set Omega), @MeasurableSet Omega (F t) B → @MeasurableSet OmegaExt (Fext t) (pi ⁻¹' B))
    (hJoint :
    (∀ (t : NNReal) (j k m : Nat) (obs : Fin k → Set Real)
      (times : Fin k → NNReal) (A : Fin m → Set NNReal) (B : Set OmegaExt),
      (∀ i, MeasurableSet (obs i)) → (∀ i, MeasurableSet (A i)) →
      @MeasurableSet OmegaExt (Fext t) B →
      Q {z | z ∈ B ∧ Nmono t (pi z) = j ∧
        (∀ i : Fin k, X (t + times i) (pi z) - X t (pi z) ∈ obs i) ∧
        (∀ i : Fin m, marks (j+1+i) z ∈ A i)} =
      Q {z | z ∈ B ∧ Nmono t (pi z) = j} *
        P {w | ∀ i : Fin k, X (times i) w ∈ obs i} *
        (∏ i : Fin m, Q {z | marks i z ∈ A i}))) :
    LocalTimeRegeneration Q Fext (fun t z => X t (pi z))
      (fun (t : NNReal) (z : OmegaExt) => ∑ i ∈ Finset.range (Nmono t (pi z) + 1), marks i z) := by
  have markedClockPrefixIncrement (M : Nat → NNReal) (a b : Nat) :
      (∑ i ∈ Finset.range (a+b+1), M i) - (∑ i ∈ Finset.range (a+1), M i) =
        ∑ i ∈ Finset.range b, M (a+1+i) := by
    rw [show a+b+1 = (a+1)+b by omega, Finset.sum_range_add]
    simp

  haveI := hQprob
  let N : NNReal → OmegaExt → Nat := fun t z => Nmono t (pi z)
  let X' : NNReal → OmegaExt → ℝ := fun t z => X t (pi z)
  let L : NNReal → OmegaExt → NNReal := fun t z => ∑ i ∈ Finset.range (N t z + 1), marks i z
  let Y : NNReal → OmegaExt → (Sum NNReal Nat → ℝ) := fun s z =>
    Sum.elim (fun u => X' (s+u) z - X' s z) (fun i => ((marks (N s z+1+i) z : NNReal) : ℝ))
  let Y₀ : OmegaExt → (Sum NNReal Nat → ℝ) := fun z =>
    Sum.elim (fun u => X' u z) (fun i => ((marks (1+i) z : NNReal) : ℝ))
  have ⟨hY₀, hStopped⟩ := markedClockStoppedEncodedLaw P F X hX hF hComplete hAdapted
    hIndependentOfPast hirreg lam hl Nmono hNmeas hNmono hNae hNloc OmegaExt mExt Q pi marks
    hQprob hQcomp hpi_meas hpi_map hm_meas hExp hIID hMarkPath hFin Fext hExt hNull hBase hJoint
  change LocalTimeRegeneration Q Fext X' L
  let S : (NNReal → ℝ) → NNReal → Set NNReal :=
    fun p t => {u | 0 < u ∧ u ≤ t ∧ p u = sSup (p '' Set.Icc 0 u)}
  have hGood : ∀ᵐ z ∂Q, X' 0 z = 0 ∧
      (∀ t, ContinuousWithinAt (fun u => X' u z) (Set.Ici t) t) ∧
      (∀ t, BddAbove ((fun u => X' u z) '' Set.Icc 0 t)) ∧
      (∀ t, (S (fun u => X' u z) t).Finite) ∧
      (∀ t, N t z = (S (fun u => X' u z) t).ncard) := by
    have hp : ∀ᵐ w ∂P,
        X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun u => X u w) (Set.Ici t) t) ∧
        (∀ t, BddAbove ((fun u => X u w) '' Set.Icc 0 t)) ∧
        (∀ t, (S (fun u => X u w) t).Finite) ∧
        (∀ t, Nmono t w = (S (fun u => X u w) t).ncard) := by
      filter_upwards [hX.2.1, hX.2.2.2.2, hFin, hNae] with w hw₀ hw hf he
      refine ⟨hw₀, fun t => (hw t).1, ?_, hf, ?_⟩
      · intro t
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun u => X u w) (fun u => (hw u).1) (fun u => by
            rcases (hw u).2 with hu | hu
            · subst u
              exact ⟨X 0 w,by simp⟩
            · exact hu) t
        exact ⟨b, fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
      · intro t
        have hh : (MaximumContactTimes X w ∩ Set.Ioc 0 t) = S (fun u => X u w) t := by
          ext u
          simp only [S, MaximumContactTimes, runningMaximum, Set.mem_inter_iff, Set.mem_Ioc,
            Set.mem_ofPred_eq]
          tauto
        simpa only [hh] using he t
    rw [← hpi_map] at hp
    exact ae_of_ae_map hpi_meas.aemeasurable hp
  let ν := Measure.map Y₀ Q
  obtain ⟨O,hO,hOgood⟩ := markedClockCanonicalTriple ν
  have hOrig : (fun z => O (Y₀ z)) =ᵐ[Q] OriginalLocalTimeTriple X' L := by
    filter_upwards [ae_of_ae_map hY₀.aemeasurable hOgood, hGood] with z ho hz
    obtain ⟨hz0,hzR,hzB,hzF,hzN⟩ := hz
    have hright (t : NNReal) : ∀ᶠ u in nhdsWithin t (Set.Ici t),
        (S (fun v => X' v z) u).ncard = (S (fun v => X' v z) t).ncard := by
      filter_upwards [hNloc (pi z) t] with u hu
      rw [← hzN, ← hzN]
      exact hu
    have hS₀ : S (fun v => X' v z) 0 = ∅ := by
      ext u
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      exact ⟨fun h => (not_lt_of_ge h.2.1) h.1, False.elim⟩
    have hn₀ : N 0 z = 0 := by rw [hzN 0, hS₀, Set.ncard_empty]
    funext t
    have hh := ho hzR hzB hzF hright t
    change O (Y₀ z) t = OriginalLocalTimeTriple X' L z t
    rw [hh]
    simp only [Y₀, Sum.elim_inl, Sum.elim_inr, Real.toNNReal_coe,
      OriginalLocalTimeTriple, drawdown, runningMaximum]
    congr 1
    congr 1
    change (∑ i ∈ Finset.range (S (fun v => X' v z) t).ncard, marks (1+i) z) = L t z - L 0 z
    rw [← hzN]
    simp only [L, hn₀]
    simpa only [Nat.zero_add] using (markedClockPrefixIncrement (fun i => marks i z) 0 (N t z)).symm
  intro T hT hContact A hA B hB
  let D : Set OmegaExt := A ∩ {z | T z ≠ ⊤}
  let μ := Q.restrict D
  let R := fun z : OmegaExt => (T z).untopD 0
  let Z := fun z : OmegaExt => Y (R z) z
  let G : Filtration NNReal mExt := ⟨Fext,hExt.1.1,hExt.1.2⟩
  have hA' := (Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation Fext T hT A).mp hA
  have hD : MeasurableSet D := Kyprianou.Ch03.strongMarkovFiniteStoppedEventMeasV1 G T hT A hA'
  have hZ : AEMeasurable Z μ :=
    ((hStopped T hT).1).mono_measure (Measure.restrict_mono (s := D) Set.inter_subset_right le_rfl)
  have hLaw : Measure.map Z μ = Q D • ν := (hStopped T hT).2 A hA
  have hContact' : ∀ᵐ z ∂Q, T z ≠ ⊤ → X' (R z) z = runningMaximum X' (R z) z := by
    rw [ae_iff]
    have he : {z | ¬ (T z ≠ ⊤ → X' (R z) z = runningMaximum X' (R z) z)} =
        {z | T z ≠ ⊤ ∧ X' (R z) z ≠ runningMaximum X' (R z) z} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact hContact
  have hScale := (Measure.ae_smul_measure_le (μ := ν) (Q D)) hOgood
  rw [← hLaw] at hScale
  have hOZ := ae_of_ae_map hZ hScale
  have hShift : (fun z => O (Z z)) =ᵐ[μ] ShiftedLocalTimeTriple X' L T := by
    filter_upwards [hOZ, ae_restrict_mem hD, ae_mono Measure.restrict_le_self hGood,
      ae_mono Measure.restrict_le_self hContact'] with z ho hz hzgood hc
    obtain ⟨_,hzR,hzB,hzF,hzN⟩ := hzgood
    have hf : T z ≠ ⊤ := hz.2
    let x : NNReal → ℝ := fun u => X' u z
    let y : NNReal → ℝ := fun u => x (R z+u) - x (R z)
    obtain ⟨hyR,hyB,hyF,hySt,hyAdd,hyMax⟩ :=
      markedClockRestartGeometry x (R z) hzR hzB (hc hf) hzF
    funext t
    have hh := ho hyR hyB hyF hySt t
    change O (Z z) t = ShiftedLocalTimeTriple X' L T z t
    rw [hh]
    simp only [Z,Y,Sum.elim_inl,Sum.elim_inr,Real.toNNReal_coe,
      ShiftedLocalTimeTriple,hf,if_false,drawdown,runningMaximum]
    change (y t, sSup (y '' Set.Icc 0 t) - y t,
      ∑ i ∈ Finset.range (S y t).ncard, marks (N (R z) z+1+i) z) =
        (y t, sSup (x '' Set.Icc 0 (R z+t)) - x (R z+t), L (R z+t) z - L (R z) z)
    rw [hyMax t]
    congr 1
    congr 1
    have hcount : N (R z+t) z = N (R z) z + (S y t).ncard := by
      rw [hzN, hzN (R z)]
      exact hyAdd t
    simp only [L, hcount]
    exact (markedClockPrefixIncrement (fun i => marks i z) (N (R z) z) (S y t).ncard).symm
  have hM := congrArg (fun m : Measure (Sum NNReal Nat → ℝ) => m (O ⁻¹' B)) hLaw
  rw [Measure.map_apply_of_aemeasurable hZ (hO hB), Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hY₀ (hO hB)] at hM
  have hLeft : μ (Z ⁻¹' (O ⁻¹' B)) = μ ((ShiftedLocalTimeTriple X' L T) ⁻¹' B) := by
    apply measure_congr
    filter_upwards [hShift] with z hz
    change (O (Z z) ∈ B) = (ShiftedLocalTimeTriple X' L T z ∈ B)
    rw [hz]
  have hRight : Q (Y₀ ⁻¹' (O ⁻¹' B)) = Q ((OriginalLocalTimeTriple X' L) ⁻¹' B) := by
    apply measure_congr
    filter_upwards [hOrig] with z hz
    change (O (Y₀ z) ∈ B) = (OriginalLocalTimeTriple X' L z ∈ B)
    rw [hz]
  rw [hLeft, hRight, Measure.restrict_apply' hD] at hM
  have hLeftSet : (ShiftedLocalTimeTriple X' L T ⁻¹' B) ∩ D =
      {z | T z ≠ ⊤ ∧ z ∈ A ∧ ShiftedLocalTimeTriple X' L T z ∈ B} := by
    ext z
    simp only [D, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have hPastSet : D = {z | T z ≠ ⊤ ∧ z ∈ A} := by
    ext z
    simp only [D, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
  have hOrigSet : (OriginalLocalTimeTriple X' L ⁻¹' B) =
      {z | OriginalLocalTimeTriple X' L z ∈ B} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hLeftSet, hPastSet, hOrigSet] at hM
  exact hM
