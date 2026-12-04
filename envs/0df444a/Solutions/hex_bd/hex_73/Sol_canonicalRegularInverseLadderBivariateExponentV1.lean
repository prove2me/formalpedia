-- Prove2me | solution 1 for canonicalRegularInverseLadderBivariateExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:37:57.607669+00:00
-- url     : https://prove2.me/submissions/ffb936a2-d6ee-4b15-9b3b-806f922a2a15

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_f7.hex_db.Thm_Kyprianou_Ch06_continuousOrMarkedLocalTimeAtMaximumV2
import Theorems.hex_35.hex_d5.Thm_Kyprianou_Ch06_WorkerC_markedContactPrefixRegeneration
import Theorems.hex_c8.hex_ec.Thm_Kyprianou_Ch06_WorkerC_markedContactPathIndependence
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_28.hex_c0.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderIncrementRegeneration
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

private theorem completedNaturalFiltrationFutureRectanglesV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F) :
    ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set Real) (D : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] D →
      P {w | w ∈ D ∧ (∀ i : Fin k, X (s+times i) w-X s w ∈ A i)} =
        P D * P {w | ∀ i : Fin k, X (times i) w ∈ A i} := by
  classical
  intro s k times A D hA hD
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Bridges.realLevySourceToPublished P X hX
  have hEq := Bridges.genericZeroNormalisation P X hX.2.1
  have hYm (u : NNReal) : Measurable (Y u) := by
    by_cases hu : u = 0 <;> simp [Y,hu,hX.1 u]
  let tau : Omega → WithTop NNReal := fun _ => s
  have hTau : IsStoppingTime F tau := by
    intro t
    by_cases ht : s ≤ t <;> simp [tau,ht]
  have hStopped (t : NNReal) : MeasurableSet[F t] (D ∩ {w | tau w ≤ (t : WithTop NNReal)}) := by
    by_cases ht : s ≤ t
    · simpa only [tau,WithTop.coe_le_coe,ht,setOf_true,inter_univ] using (F.mono ht) _ hD
    · simp only [tau,WithTop.coe_le_coe,ht,setOf_false,inter_empty,MeasurableSet.empty]
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F Y hY hNatural
    tau hTau (fun _ => s) (fun _ _ => rfl) D hStopped
  let I := D.indicator (fun _ : Omega => (1 : Real))
  let V (w : Omega) (t : NNReal) := Y (s+t) w - Y s w
  let Z (w : Omega) (t : NNReal) := Y t w
  let E : Set (NNReal → Real) := {x | ∀ i : Fin k, x (times i) ∈ A i}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i : Fin k, (fun x : NNReal → Real => x (times i)) ⁻¹' A i from by ext x; simp [E]]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply (times i)) (hA i)
  have hI : Measurable I := measurable_const.indicator (F.le s _ hD)
  have hV : Measurable V := measurable_pi_lambda _ fun t => (hYm (s+t)).sub (hYm s)
  have hZ : Measurable Z := measurable_pi_lambda _ hYm
  have hIpre : I ⁻¹' ({1} : Set Real) = D := by
    ext w
    by_cases hw : w ∈ D <;> simp [I,hw]
  have ht : {w | tau w ≠ ⊤} = (univ : Set Omega) := by ext w; exact iff_of_true WithTop.coe_ne_top trivial
  simp only [bne_iff_ne,ht,Measure.restrict_univ] at hLaw
  change Measure.map (fun w => (I w,V w)) P = (Measure.map I P).prod (Measure.map Z P) at hLaw
  have hRect := congrArg (fun M : Measure (Real × (NNReal → Real)) => M (({1} : Set Real) ×ˢ E)) hLaw
  rw [Measure.map_apply (hI.prodMk hV) ((measurableSet_singleton 1).prod hE),
    Measure.prod_prod,Measure.map_apply hI (measurableSet_singleton 1),hIpre,Measure.map_apply hZ hE] at hRect
  have hL : (fun w => (I w,V w)) ⁻¹' (({1} : Set Real) ×ˢ E) =ᵐ[P]
      {w | w ∈ D ∧ ∀ i : Fin k, X (s+times i) w-X s w ∈ A i} := by
    filter_upwards [hEq] with w hw
    apply propext
    change (I w ∈ ({1} : Set Real) ∧ ∀ i : Fin k, Y (s+times i) w - Y s w ∈ A i) ↔
      (w ∈ D ∧ ∀ i : Fin k, X (s+times i) w-X s w ∈ A i)
    rw [show (I w ∈ ({1} : Set Real)) ↔ w ∈ D from Set.ext_iff.mp hIpre w]
    have hz (u : NNReal) : Y u w = X u w := hw u
    simp only [hz]
  have hR : Z ⁻¹' E =ᵐ[P] {w | ∀ i : Fin k, X (times i) w ∈ A i} := by
    filter_upwards [hEq] with w hw
    apply propext
    change (∀ i : Fin k, Y (times i) w ∈ A i) ↔
      (∀ i : Fin k, X (times i) w ∈ A i)
    have hz (u : NNReal) : Y u w = X u w := hw u
    simp only [hz]
  rw [measure_congr hL,measure_congr hR] at hRect
  exact hRect


private theorem canonicalRegularClockWithCompleteLevyFiltrationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hRegular : IsRegularFor P X 0 (Ici 0)) :
    ∃ (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) (L : NNReal → Omega → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) ∧
      (∀ t A, P A = 0 → @MeasurableSet Omega (F t) A) ∧
      (∀ t, @Measurable Omega Real (F t) inferInstance (X t)) := by
  classical
  obtain ⟨F,hNat,hRC,hF⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hComplete (t : NNReal) (A : Set Omega) (hA : P A = 0) :
      @MeasurableSet Omega (F t) A := by
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Omega | ∃ N : Set Omega, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hN,hAN⟩)
  have hAdapted (t : NNReal) : @Measurable Omega Real (F t) inferInstance (X t) := by
    have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P
      (fun t w => if t = 0 then 0 else X t w) F hNat t
    by_cases ht : t = 0
    · subst t
      intro A hA
      by_cases hz : (0 : Real) ∈ A
      · have hn : P (X 0 ⁻¹' A)ᶜ = 0 := by
          rw [← measure_empty (μ := P)]
          apply measure_congr
          filter_upwards [hX.2.1] with w hw
          apply propext
          change (¬ X 0 w ∈ A) ↔ False
          simp [hw,hz]
        simpa only [compl_compl] using (hComplete 0 _ hn).compl
      · apply hComplete 0
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [hX.2.1] with w hw
        apply propext
        change X 0 w ∈ A ↔ False
        simp [hw,hz]
    · simpa [ht] using h
  have hF' : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t) :=
    ⟨hF,fun t => by
      apply le_antisymm
      · exact le_iInf fun u => F.mono u.2.le
      · have hh := hRC.1 t
        rw [Filtration.rightCont_apply] at hh
        have hn : (nhdsWithin t (Ioi t)).NeBot := by infer_instance
        rw [if_pos hn] at hh
        apply le_trans _ hh
        exact le_iInf fun j => le_iInf fun hj => iInf_le (fun u : {u : NNReal // t < u} => F u.1) ⟨j,hj⟩⟩
  obtain ⟨L,hC,_⟩ := ((Kyprianou.Ch06.continuousOrMarkedLocalTimeAtMaximumV2 P
    (fun t => F t) X hX hF' hComplete hAdapted
    (completedNaturalFiltrationFutureRectanglesV1 P F X hX hNat)).1).mpr hRegular
  obtain ⟨hFC,hL,hPath,hNonzero,hRegen⟩ := hC
  have hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0 :=
    hPath.mono (fun _ hw => ⟨hw.1,hw.2.2.1⟩)
  refine ⟨F,L,hNat,?_,hCont,hComplete,hAdapted⟩
  refine ⟨hFC,hF'.2,hL,?_,hNonzero,hRegen,fun _ => hCont,?_⟩
  · filter_upwards [hPath] with w hw
    exact ⟨fun t => hw.1.continuousWithinAt,hw.2.1,hw.2.2.2⟩
  · intro hi
    exfalso
    unfold IsRegularFor at hRegular
    unfold IsIrregularFor at hi
    exact zero_ne_one (hi.symm.trans hRegular)

private theorem continuousLadderRegenerativeVersionsInCompatibleFiltrationV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let A (r : NNReal) (w : Omega) :=
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
    ∃ (G : NNReal → MeasurableSpace Omega) (Z : NNReal → Omega → NNReal × NNReal)
      (R : NNReal → Set Omega),
      (∀ r, G r ≤ m) ∧
      (∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r)) ∧
      (∀ r, MeasurableSet[G r] (R r)) ∧
      (∀ r, Z r =ᵐ[P] A r) ∧ (∀ r, R r =ᵐ[P] S r) ∧
      (∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
        ∀ B : Set (NNReal × NNReal), MeasurableSet B →
          P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
            P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by
  classical
  dsimp only
  let T (r : NNReal) (w : Omega) := inverseLocalTime L r w
  let G (r : NNReal) := InformationAtStop F (T r) ⊓ m
  let A (r : NNReal) (w : Omega) := ((T r w).untopD 0,
    (runningMaximum X ((T r w).untopD 0) w).toNNReal)
  let Z (r : NNReal) (w : Omega) := ((T r w).untopD 0,(X ((T r w).untopD 0) w).toNNReal)
  let R (r : NNReal) := {w | T r w ≠ ⊤}
  have hStop (r : NNReal) : IsStopTime F (T r) :=
    (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hL hComplete r).1
  have hTinfo (r : NNReal) : @Measurable Omega (WithTop NNReal) (InformationAtStop F (T r))
      inferInstance (T r) :=
    (Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes F (T r) (T r)
      hL.1.1 (hStop r) (hStop r) (fun _ => le_rfl)).2
  have hTm (r : NNReal) : Measurable (T r) := by
    apply measurable_of_Iic
    intro q
    cases q using WithTop.recTopCoe with
    | top => simp
    | coe q => exact hL.1.2 q _ (hStop r q)
  have hUinfo (r : NNReal) : @Measurable Omega Real (InformationAtStop F (T r)) inferInstance
      (fun w => X ((T r w).untopD 0) w) :=
    Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete P F hL.1 hComplete X hAdapted
      (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1) (T r) (hStop r)
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hUm (r : NNReal) : Measurable (fun w => X ((T r w).untopD 0) w) := by
    have hC : Measurable (fun w => (fun t => X t w,(T r w).untopD 0)) :=
      (measurable_pi_lambda _ hX.1).prodMk ((WithTop.measurable_untopD 0).comp (hTm r))
    apply (hE.comp hC).congr_ae (μ := P)
    filter_upwards [hX.2.2.2.2] with w hw
    exact hEval (fun t => X t w) (fun t => (hw t).1) ((T r w).untopD 0)
  have hTg (r : NNReal) : @Measurable Omega (WithTop NNReal) (G r) inferInstance (T r) :=
    measurable_iff_comap_le.mpr (le_inf (hTinfo r).comap_le (hTm r).comap_le)
  have hUg (r : NNReal) : @Measurable Omega Real (G r) inferInstance
      (fun w => X ((T r w).untopD 0) w) :=
    measurable_iff_comap_le.mpr (le_inf (hUinfo r).comap_le (hUm r).comap_le)
  have hZg (r : NNReal) : @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r) :=
    ((WithTop.measurable_untopD 0).comp (hTg r)).prodMk (measurable_real_toNNReal.comp (hUg r))
  have hRg (r : NNReal) : MeasurableSet[G r] (R r) :=
    ((hTg r) (measurableSet_singleton ⊤)).compl
  have hZA (r : NNReal) : Z r =ᵐ[P] A r := by
    filter_upwards [hX.2.2.2.2,hL.2.2.2.1,hCont] with w hx hl hc
    by_cases hf : T r w = ⊤
    · simp [Z,A,hf,runningMaximum]
    · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hf
      have hb (t : NNReal) : BddAbove ((fun q => X q w) '' Icc 0 t) := by
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
          (fun q => X q w) (fun q => (hx q).1)
          (fun q => by
            rcases (hx q).2 with h | h
            · subst q; exact ⟨X 0 w,by simp⟩
            · exact h) t
        exact ⟨b,fun y ⟨q,hq,hy⟩ => hy ▸ hb ⟨⟨q,hq⟩,rfl⟩⟩
      have hlevel := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w
        hl.2.1 hc.1 hc.2 r v hv.symm).1
      have he := Kyprianou.Ch06.WorkerC.continuousInverseContact X L w
        (fun q => (hx q).1) hb hl.2.1 hl.2.2 r v hv.symm hlevel
      simp only [Z,A,← hv,WithTop.untopD_coe,he]
  refine ⟨G,Z,R,fun r => inf_le_right,hZg,hRg,hZA,fun r => EventuallyEq.rfl,?_⟩
  intro s t D hD B hB
  have hinfo : MeasurableSet[InformationAtStop F (T s)] D := (show G s ≤ InformationAtStop F (T s) from inf_le_left) D hD
  have hreg := Kyprianou.Ch06.WorkerC.continuousKilledLadderIncrementRegeneration
    P F X L hX hL hComplete hCont s t D hinfo B hB
  have hA0 : P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
      P {w | T (s+t) w ≠ ⊤ ∧ w ∈ D ∧ A (s+t) w - A s w ∈ B} := by
    apply measure_congr
    filter_upwards [hZA s,hZA (s+t)] with w hs ht
    apply propext
    change ((w ∈ D ∧ T (s+t) w ≠ ⊤) ∧ Z (s+t) w-Z s w ∈ B) ↔
      (T (s+t) w ≠ ⊤ ∧ w ∈ D ∧ A (s+t) w-A s w ∈ B)
    rw [hs,ht]
    tauto
  have hA1 : D ∩ R s = {w | T s w ≠ ⊤ ∧ w ∈ D} := by
    ext w; exact and_comm
  have hA2 : P (R t ∩ Z t ⁻¹' B) = P {w | T t w ≠ ⊤ ∧ A t w ∈ B} := by
    apply measure_congr
    filter_upwards [hZA t] with w ht
    change (T t w ≠ ⊤ ∧ Z t w ∈ B) = (T t w ≠ ⊤ ∧ A t w ∈ B)
    rw [ht]
  rw [hA0,hA1,hA2]
  exact hreg

private theorem killedRegenerativeKernelConvolutionV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Omega)
    (Z : NNReal → Omega → NNReal × NNReal) (R : NNReal → Set Omega)
    (hG : ∀ r, G r ≤ m)
    (hZ : ∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r))
    (hR : ∀ r, MeasurableSet[G r] (R r))
    (hAdd : ∀ s t, ∀ᵐ w ∂P, w ∈ R (s+t) →
      Z s w + (Z (s+t) w - Z s w) = Z (s+t) w)
    (hReg : ∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
        P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) :
    let K (r : NNReal) := Measure.map (Z r) (P.restrict (R r))
    (∀ r, K r univ ≤ 1) ∧
    ∀ s t, K (s+t) =
      Measure.map (fun p : (NNReal × NNReal) × (NNReal × NNReal) => p.1 + p.2)
        ((K s).prod (K t)) := by
  dsimp only
  let K (r : NNReal) := Measure.map (Z r) (P.restrict (R r))
  have hZm (r : NNReal) : Measurable (Z r) := (hZ r).mono (hG r) le_rfl
  have hRm (r : NNReal) : MeasurableSet (R r) := hG r _ (hR r)
  have hKu (r : NNReal) : K r univ = P (R r) := by
    rw [show K r = Measure.map (Z r) (P.restrict (R r)) from rfl,
      Measure.map_apply (hZm r) MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have hK (r : NNReal) : IsFiniteMeasure (K r) := ⟨by
    rw [hKu]
    exact measure_lt_top P _⟩
  constructor
  · intro r
    change K r univ ≤ 1
    rw [hKu]
    exact prob_le_one
  · intro s t
    change K (s+t) = Measure.map _ ((K s).prod (K t))
    let V (w : Omega) := Z (s+t) w - Z s w
    have hV : Measurable V :=
      ((hZm (s+t)).fst.sub (hZm s).fst).prodMk ((hZm (s+t)).snd.sub (hZm s).snd)
    have hPair : Measurable (fun w => (Z s w,V w)) := (hZm s).prodMk hV
    have hJoint : Measure.map (fun w => (Z s w,V w)) (P.restrict (R (s+t))) = (K s).prod (K t) := by
      symm
      apply Measure.prod_eq
      intro A B hA hB
      let D := Z s ⁻¹' A
      have hD : MeasurableSet[G s] D := hZ s hA
      have hDm : MeasurableSet D := hZm s hA
      have hBm : MeasurableSet (V ⁻¹' B) := hV hB
      have hreg := hReg s t D hD B hB
      have he : (fun w => (Z s w,V w)) ⁻¹' (A ×ˢ B) ∩ R (s+t) =
          D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B} := by
        ext w; simp only [D,V,mem_preimage,mem_inter_iff,mem_prod,mem_setOf_eq]; tauto
      rw [Measure.map_apply hPair (hA.prod hB),Measure.restrict_apply (hPair (hA.prod hB)),he,hreg]
      change P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B) = _
      change _ = (Measure.map (Z s) (P.restrict (R s))) A *
         (Measure.map (Z t) (P.restrict (R t))) B
      rw [Measure.map_apply (hZm s) hA,Measure.map_apply (hZm t) hB,
        Measure.restrict_apply hDm,Measure.restrict_apply (hZm t hB),inter_comm (R t)]
    let add : (NNReal × NNReal) × (NNReal × NNReal) → NNReal × NNReal := fun p => p.1 + p.2
    have hAm : Measurable add :=
      (measurable_fst.fst.add measurable_snd.fst).prodMk
        (measurable_fst.snd.add measurable_snd.snd)
    change K (s+t) = Measure.map add ((K s).prod (K t))
    rw [← hJoint,Measure.map_map hAm hPair]
    unfold K
    symm
    apply Measure.map_congr
    change ∀ᵐ w ∂(P.restrict (R (s+t))), Z s w + (Z (s+t) w - Z s w) = Z (s+t) w
    rw [ae_restrict_iff' (hRm (s+t))]
    exact hAdd s t

private theorem inverseLadderObservableKernelsFromRegenerationV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (G : NNReal → MeasurableSpace Omega)
    (Z : NNReal → Omega → NNReal × NNReal) (R : NNReal → Set Omega)
    (hG : ∀ r, G r ≤ m)
    (hZ : ∀ r, @Measurable Omega (NNReal × NNReal) (G r) inferInstance (Z r))
    (hR : ∀ r, MeasurableSet[G r] (R r))
    (hZY : ∀ r, Z r =ᵐ[P] fun w =>
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal))
    (hRS : ∀ r, R r =ᵐ[P] {w | inverseLocalTime L r w ≠ ⊤})
    (hReg : ∀ s t, ∀ D : Set Omega, MeasurableSet[G s] D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P (D ∩ R (s+t) ∩ {w | Z (s+t) w-Z s w ∈ B}) =
        P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) :
    let Y (r : NNReal) (w : Omega) :=
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
    let K (r : NNReal) := Measure.map (Y r) (P.restrict (S r))
    (∀ r, Measurable (Y r)) ∧ (∀ r, MeasurableSet (S r)) ∧
      (∀ r, K r univ ≤ 1) ∧
      ∀ s t, K (s+t) =
        Measure.map (fun p : (NNReal × NNReal) × (NNReal × NNReal) => p.1 + p.2)
          ((K s).prod (K t)) := by
  classical
  dsimp only
  let Y (r : NNReal) (w : Omega) :=
    ((inverseLocalTime L r w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
  let S (r : NNReal) := {w | inverseLocalTime L r w ≠ ⊤}
  have hYm (r : NNReal) : Measurable (Y r) := ((hZ r).mono (hG r) le_rfl).congr_ae (hZY r)
  have hSm (r : NNReal) : MeasurableSet (S r) := by
    have he : P {w | ¬ (w ∈ S r ↔ w ∈ R r)} = 0 := by
      rw [← ae_iff]
      filter_upwards [(hRS r).symm] with w hw
      exact Iff.of_eq hw
    have h1 : P (S r \ R r) = 0 := measure_mono_null (t := {w | ¬ (w ∈ S r ↔ w ∈ R r)})
      (fun w hw h => hw.2 (h.mp hw.1)) he
    have h2 : P (R r \ S r) = 0 := measure_mono_null (t := {w | ¬ (w ∈ S r ↔ w ∈ R r)})
      (fun w hw h => hw.2 (h.mpr hw.1)) he
    have hAB : S r = (R r \ (R r \ S r)) ∪ (S r \ R r) := by ext w; simp; tauto
    rw [hAB]
    exact ((hG r _ (hR r)).diff (measurableSet_of_null h2)).union (measurableSet_of_null h1)
  have hAdd (s t : NNReal) : ∀ᵐ w ∂P, w ∈ R (s+t) →
      Z s w + (Z (s+t) w - Z s w) = Z (s+t) w := by
    filter_upwards [hZY s,hZY (s+t),hRS (s+t),hX.2.2.2.2] with w hs ht hsurv hpath hw
    change Z s w = Y s w at hs
    change Z (s+t) w = Y (s+t) w at ht
    have hτ := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
      (show s ≤ s+t from le_self_add)
    have hfn : inverseLocalTime L (s+t) w ≠ ⊤ := by
      change (w ∈ R (s+t)) = (w ∈ S (s+t)) at hsurv
      exact Iff.of_eq hsurv |>.mp hw
    have hfs : inverseLocalTime L s w ≠ ⊤ := ne_top_of_le_ne_top hfn hτ
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hfs
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hfn
    change inverseLocalTime L s w ≤ inverseLocalTime L (s+t) w at hτ
    rw [← ha,← hb] at hτ
    have hab := WithTop.coe_le_coe.mp hτ
    have hbound : BddAbove ((fun u => X u w) '' Icc 0 b) := by
      obtain ⟨u,hu⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun r => X r w) (fun r => (hpath r).1)
        (fun r => by
          rcases (hpath r).2 with h | h
          · subst r; exact ⟨X 0 w,by simp⟩
          · exact h) b
      exact ⟨u,fun y ⟨r,hr,hy⟩ => hy ▸ hu ⟨⟨r,hr⟩,rfl⟩⟩
    have hmax : runningMaximum X a w ≤ runningMaximum X b w := by
      unfold runningMaximum
      apply csSup_le_csSup hbound
      · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      · exact image_mono (Icc_subset_Icc_right hab)
    have hY1 : (Y s w).1 ≤ (Y (s+t) w).1 := by
      simpa only [Y,← ha,← hb,WithTop.untopD_coe] using hab
    have hY2 : (Y s w).2 ≤ (Y (s+t) w).2 := by
      simpa only [Y,← ha,← hb,WithTop.untopD_coe] using Real.toNNReal_mono hmax
    rw [hs,ht]
    apply Prod.ext
    · exact add_tsub_cancel_of_le hY1
    · exact add_tsub_cancel_of_le hY2
  have hk := killedRegenerativeKernelConvolutionV1 P G Z R hG hZ hR hAdd hReg
  have heq (r : NNReal) : Measure.map (Z r) (P.restrict (R r)) =
      Measure.map (Y r) (P.restrict (S r)) := by
    rw [Measure.restrict_congr_set (hRS r)]
    apply Measure.map_congr
    exact (hZY r).filter_mono (ae_mono Measure.restrict_le_self)
  simp_rw [heq] at hk
  exact ⟨hYm,hSm,hk.1,hk.2⟩

private theorem continuousInverseLadderIsInitiallyContinuousV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hSupport : ∀ᵐ w ∂P, Monotone (fun r => L r w) ∧ HasLocalTimeSupportAtMaximum X L w) :
    let Y (r : Real) (w : Omega) :=
      ((inverseLocalTime L r.toNNReal w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
    let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
    ∀ᵐ w ∂P, Y 0 w = (0,0) ∧ w ∈ S 0 ∧
      ContinuousWithinAt (fun r => Y r w) (Ici 0) 0 ∧
      ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, w ∈ S r := by
  dsimp only
  let Y (r : Real) (w : Omega) :=
    ((inverseLocalTime L r.toNNReal w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
  let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
  filter_upwards [hX.2.1,hSupport,hX.2.2.2.2] with w hz hw hp
  obtain ⟨f, hf, hsupp⟩ := hw.2
  let μ := f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac (0 : NNReal)
  have hcontact : (0 : NNReal) ∈ MaximumContactTimes X w := by
    change X 0 w = runningMaximum X 0 w
    simp [runningMaximum, Icc_self]
  have hsupport : (0 : NNReal) ∈ μ.support := by
    change (0 : NNReal) ∈ (f.measure +
      ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac 0).support
    rw [hsupp]
    exact subset_closure hcontact
  have hpositive (e : NNReal) (he : 0 < e) : 0 < L e w := by
    by_contra hn
    have hLe : L e w = 0 := le_antisymm (le_of_not_gt hn) zero_le
    have hL0 : L 0 w = 0 := le_antisymm
      ((hw.1 (zero_le : (0 : NNReal) ≤ e)).trans_eq hLe) zero_le
    have hμ : μ = f.measure := by simp [μ, hL0]
    have hAtom : f.measure {0} = 0 := by
      have hf0 : Function.leftLim (fun t : NNReal => f t) 0 = f 0 :=
        leftLim_eq_of_isBot (fun _ => bot_le)
      rw [StieltjesFunction.measure_singleton, hf0, sub_self, ENNReal.ofReal_zero]
    have hIoc : f.measure (Ioc 0 e) = 0 := by
      rw [StieltjesFunction.measure_Ioc, hf, hf, hLe, hL0]
      simp
    have hnull : μ (Iio e) = 0 := by
      rw [hμ]
      apply le_antisymm _ bot_le
      calc
        f.measure (Iio e) ≤ f.measure ({0} ∪ Ioc 0 e) := measure_mono (by
          intro t ht
          by_cases h : t = 0
          · exact Or.inl h
          · exact Or.inr ⟨bot_lt_iff_ne_bot.mpr h, le_of_lt ht⟩)
        _ ≤ f.measure {0} + f.measure (Ioc 0 e) := measure_union_le _ _
        _ = 0 := by rw [hAtom, hIoc, add_zero]
    exact (ne_of_gt ((Measure.mem_support_iff_forall 0).mp hsupport
      (Iio e) (Iio_mem_nhds he))) hnull
  have hinv : inverseLocalTime L 0 w = 0 := by
    cases h : inverseLocalTime L 0 w using WithTop.recTopCoe with
    | top =>
      have hle : inverseLocalTime L 0 w ≤ ((1 : NNReal) : WithTop NNReal) :=
        sInf_le ⟨1,hpositive 1 zero_lt_one,rfl⟩
      rw [h] at hle
      exact (WithTop.not_top_le_coe 1 hle).elim
    | coe u =>
      by_contra hn
      have hu : 0 < u := by
        apply bot_lt_iff_ne_bot.mpr
        intro hu
        apply hn
        simp [hu]
      have hle : inverseLocalTime L 0 w ≤ ((u / 2 : NNReal) : WithTop NNReal) :=
        sInf_le ⟨u / 2, hpositive _ (by positivity), rfl⟩
      rw [h] at hle
      exact (not_le_of_gt (half_lt_self hu)) (WithTop.coe_le_coe.mp hle)
  have hY0 : Y 0 w = (0,0) := by simp [Y,hinv,runningMaximum,hz]
  have hS0 : w ∈ S 0 := by
    change inverseLocalTime L (0 : Real).toNNReal w ≠ ⊤
    rw [Real.toNNReal_zero,hinv]
    exact (WithTop.coe_ne_top (a := (0 : NNReal)))
  let H : NNReal := L 1 w / 2
  have hH0 : 0 < H := div_pos (hpositive 1 zero_lt_one) (by positivity)
  have hHL : H < L 1 w := half_lt_self (hpositive 1 zero_lt_one)
  have hF : inverseLocalTime L H w ≠ ⊤ := by
    have hh : inverseLocalTime L H w ≤ ((1 : NNReal) : WithTop NNReal) :=
      sInf_le ⟨1,hHL,rfl⟩
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hh
  let V (r : NNReal) :=
    let u := (inverseLocalTime L (min r H) w).untopD 0
    (u,(runningMaximum X u w).toNNReal)
  have hv : ContinuousWithinAt V (Ici 0) 0 :=
    ((Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w H hF hp).2.2 0).1
  have hg : ContinuousWithinAt (fun r : Real => V r.toNNReal) (Ici 0) 0 := by
    have hv' : ContinuousWithinAt V (Ici 0) ((0 : Real).toNNReal) := by
      rwa [Real.toNNReal_zero]
    have hTo : ContinuousWithinAt Real.toNNReal (Ici 0) (0 : Real) :=
      continuous_real_toNNReal.continuousWithinAt
    exact hv'.comp hTo (fun _ _ => mem_Ici.mpr zero_le)
  have hev : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, r.toNNReal < H := by
    have hh : Iio H ∈ 𝓝 ((0 : ℝ).toNNReal) := Iio_mem_nhds (by simpa using hH0)
    exact mem_nhdsWithin_of_mem_nhds (continuous_real_toNNReal.continuousAt.preimage_mem_nhds hh)
  have hsame (r : Real) (hr : r.toNNReal < H) : V r.toNNReal = Y r w := by
    simp only [V,Y,min_eq_left hr.le]
  have hYc : ContinuousWithinAt (fun r => Y r w) (Ici 0) 0 := by
    unfold ContinuousWithinAt
    have h := hg.tendsto
    change Tendsto (fun r : Real => V r.toNNReal) _ (𝓝 (V ((0 : ℝ).toNNReal))) at h
    rw [hsame 0 (by simpa using hH0)] at h
    exact h.congr' (hev.mono hsame)
  refine ⟨hY0,hS0,hYc,hev.mono ?_⟩
  intro r hr
  have hh : inverseLocalTime L r.toNNReal w ≤ ((1 : NNReal) : WithTop NNReal) :=
    sInf_le ⟨1,hr.trans hHL,rfl⟩
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hh

private theorem continuousInverseLadderBivariateExponentInCompatibleFiltrationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hCont0 : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑(tau.untopD 0 : NNReal) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑r : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  classical
  let Y (r : Real) (w : Omega) :=
    ((inverseLocalTime L r.toNNReal w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
  let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
  let μ (r : Real) := Measure.map (Y (max r 0)) (P.restrict (S (max r 0)))
  let G (p : ℂ × ℂ) (r : Real) :=
    ∫ y, Complex.exp (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ))) ∂μ r
  obtain ⟨H,Z,R,hH,hZ,hR,hZY,hRS,hReg⟩ :=
    continuousLadderRegenerativeVersionsInCompatibleFiltrationV1 P F X L hX hL hComplete hAdapted hCont0
  obtain ⟨hY',hS',hK,hConv'⟩ :=
    inverseLadderObservableKernelsFromRegenerationV1 P X L hX H Z R hH hZ hR hZY hRS hReg
  have hY (r : Real) : Measurable (Y r) := hY' r.toNNReal
  have hS (r : Real) : MeasurableSet (S r) := hS' r.toNNReal
  have h0 := continuousInverseLadderIsInitiallyContinuousV1 P X L hX
    (hL.2.2.2.1.mono (fun _ hw => hw.2))
  have hConv (s t : Real) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      Measure.map (Y (s+t)) (P.restrict (S (s+t))) =
        Measure.map (fun z : (NNReal × NNReal) × (NNReal × NNReal) => z.1 + z.2)
          ((Measure.map (Y s) (P.restrict (S s))).prod (Measure.map (Y t) (P.restrict (S t)))) := by
    simp only [Y,S,Real.toNNReal_add hs ht]
    exact hConv' s.toNNReal t.toNNReal
  obtain ⟨hF,hMass,hZero,hTime,hSem,hFormula⟩ :=
    survivingBivariateLawKernelAnalyticInputsV1 P Y S hY hS h0 hConv
  obtain ⟨k,hExp,hCont,hDiff⟩ := bivariateLaplaceSubprobabilitySemigroupExponentV1
    μ hF hMass hZero G (fun _ _ => rfl) hTime (fun p _ _ => hSem p)
  refine ⟨k,?_,hCont,hDiff⟩
  intro a b ha hb r
  have hex := hExp (a,b) ha hb (r : Real) r.2
  have hf := hFormula (a,b) (r : Real) r.2
  change G (a,b) (r : Real) = ∫ w, (S (r : Real)).indicator
    (fun w => Complex.exp (-(a * (↑((Y (r : Real) w).1 : ℝ) : ℂ) +
      b * (↑((Y (r : Real) w).2 : ℝ) : ℂ)))) w ∂P at hf
  rw [hf] at hex
  rw [← hex]
  apply integral_congr_ae
  filter_upwards [hX.2.1,hX.2.2.2.2] with w hw hPath
  let tau := inverseLocalTime L r w
  have hN : (r : Real).toNNReal = r := by simp
  by_cases ht : tau = ⊤
  · have hmem : w ∉ S (r : Real) := by
      change ¬ (inverseLocalTime L (r : Real).toNNReal w ≠ ⊤)
      rw [hN]
      exact not_not_intro ht
    rw [indicator_of_notMem hmem]
    change (if tau = ⊤ then _ else _) = 0
    rw [if_pos ht]
  · have hmem : w ∈ S (r : Real) := by
      change inverseLocalTime L (r : Real).toNNReal w ≠ ⊤
      rw [hN]
      exact ht
    rw [indicator_of_mem hmem]
    have hBound (u : NNReal) : BddAbove ((fun t => X t w) '' Icc 0 u) := by
      obtain ⟨v,hv⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun t => X t w) (fun t => (hPath t).1) (fun t => by
          rcases (hPath t).2 with h | h
          · subst t; exact ⟨X 0 w,by simp⟩
          · exact h) u
      exact ⟨v,fun y ⟨t,ht',hy⟩ => hy ▸ hv ⟨⟨t,ht'⟩,rfl⟩⟩
    have hNonneg (u : NNReal) : 0 ≤ runningMaximum X u w := by
      rw [← hw]
      exact le_csSup (hBound u) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hn : inverseLocalTime L r w ≠ ⊤ := ht
    simp only [hn,if_false,Y,hN,Real.coe_toNNReal _ (hNonneg _)]


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hRegular : IsRegularFor P X 0 (Ici 0)) :
    ∃ (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
      (L : NNReal → Omega → NNReal) (k : ℂ → ℂ → ℂ),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) ∧
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let tau := inverseLocalTime L r w
              if tau = ⊤ then 0 else Complex.exp (-
                (a * (↑(tau.untopD 0 : NNReal) : ℂ) +
                  b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑r : ℂ) * k a b)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) := by
  obtain ⟨F,L,hNat,hL,hCont,hComplete,hAdapted⟩ :=
    canonicalRegularClockWithCompleteLevyFiltrationV1 P X hX hRegular
  obtain ⟨k,hExp,hC,hDiff⟩ := continuousInverseLadderBivariateExponentInCompatibleFiltrationV1
    P (fun t => F t) X L hX hL hComplete hAdapted hCont
  exact ⟨F,L,k,hNat,hL,hCont,hExp,hC,hDiff⟩
