-- Prove2me | solution 1 for intrinsicIrregularContactPrefixRegenerationOnAnySpaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:20:08.741465+00:00
-- url     : https://prove2.me/submissions/77e6bd4d-d307-4f0f-83ad-22f1d20229f7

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


private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA


private theorem intrinsicIrregularContactPrefixRegenerationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (L : NNReal → Omega → NNReal) (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
  classical
  dsimp only
  let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  let Y : Nat → Omega → NNReal × NNReal := fun n w =>
    ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
  let d0 := TopologicalSpace.denseSeq NNReal
  let d (n : Nat) : NNReal := if d0 n = 0 then 1 else d0 n
  have hd0 : Dense (range d0) := TopologicalSpace.denseRange_denseSeq NNReal
  have hp : Dense (Ioi (0 : NNReal)) := by
    intro x
    rw [closure_Ioi]
    exact mem_Ici.mpr (show (0 : NNReal) ≤ x from zero_le)
  have hd : Dense (range d) := by
    apply dense_iff_inter_open.mpr
    intro U hU hne
    obtain ⟨x,⟨n,hn⟩,hx⟩ := hd0.exists_mem_open (hU.inter isOpen_Ioi)
      (hp.inter_open_nonempty U hU hne)
    refine ⟨x,hx.1,⟨n,?_⟩⟩
    simp [d,hn,ne_of_gt (show 0 < x from hx.2)]
  have hpos (n : Nat) : 0 < d n := by
    by_cases h : d0 n = 0
    · simp [d,h]
    · simpa [d,h,pos_iff_ne_zero]
  obtain ⟨_,_,Tv,Yv,_,_,_,_,hTv,hYv,_,hAE⟩ :=
    Kyprianou.Ch06.WorkerC.markedContactPathIndependence P X hX L hMarked d hd hpos
  have hTeq : Tv =ᵐ[P] fun w n => T n w := by
    filter_upwards [hAE] with w hw
    exact funext hw.1
  have hYeq : Yv =ᵐ[P] fun w n => Y n w := by
    filter_upwards [hAE] with w hw
    funext n
    rw [hw.2.1 n,hw.1 n]
  have hT (n : Nat) : Measurable (T n) :=
    (measurable_pi_apply n).comp (hTv.congr_ae hTeq)
  have hY (n : Nat) : Measurable (Y n) :=
    (measurable_pi_apply n).comp (hYv.congr_ae hYeq)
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
  obtain ⟨E,mE,hExt⟩ :=
    (Kyprianou.Ch06.continuousOrMarkedLocalTimeAtMaximumV2 P (fun t => F t) X hX hF'
      hComplete hAdapted (completedNaturalFiltrationFutureRectanglesV1 P F X hX hNat)).2
      hirr 1 zero_lt_one
  letI : MeasurableSpace E := mE
  obtain ⟨Q,pi,M,G,N,J,hQ,hpi,hmap,hM,hG,hGrc,hGC,hGcompat,hN,hJ,hFin,hcount,
    hTail,hIID,hMI,hVis,hFresh,hFuture,hLocal⟩ := hExt
  letI : IsProbabilityMeasure Q := hQ
  have hpQ : MeasurePreserving pi Q P := ⟨hpi,hmap⟩
  let Z (t : NNReal) (w : E) := X t (pi w)
  have hZ : IsRealLevyProcess Q Z := realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi hpQ X hX
  have hI : IsIrregularFor Q Z 0 (Ici 0) := by
    change Q (pi ⁻¹' {w | firstEntranceTime X 0 (Ici 0) w = 0}) = 0
    obtain ⟨A,hA,hAm,hAz⟩ := exists_measurable_superset_of_null hirr
    apply measure_mono_null (preimage_mono hA)
    rw [← Measure.map_apply hpi hAm,hmap,hAz]
  have hMarkedQ : IsIndependentlyMarkedMaximumClock Q Z J := hLocal.2.2.2.2.2.2.2 hI
  have hZadapt (t : NNReal) : @Measurable E Real (G t) inferInstance (Z t) := by
    intro A hA
    exact hGcompat t _ (hAdapted t hA)
  have hPfx := Kyprianou.Ch06.WorkerC.markedContactPrefixRegeneration Q G Z J hZ hLocal
    hGC hZadapt hMarkedQ
  dsimp only at hPfx
  intro n k D hD B hB
  let W (w : Omega) := (fun i : Fin (n+1) => (T i.val w,Y i.val w))
  let A0 : Set Omega := {w | T (n+k) w ≠ ⊤ ∧ W w ∈ D ∧ Y (n+k) w - Y n w ∈ B}
  let A1 : Set Omega := {w | T n w ≠ ⊤ ∧ W w ∈ D}
  let A2 : Set Omega := {w | T k w ≠ ⊤ ∧ Y k w ∈ B}
  have hW : Measurable W :=
    measurable_pi_lambda _ (fun i : Fin (n+1) => (hT i.val).prodMk (hY i.val))
  have hDiff : Measurable (fun w => Y (n+k) w - Y n w) :=
    ((hY (n+k)).fst.sub (hY n).fst).prodMk ((hY (n+k)).snd.sub (hY n).snd)
  have hnTop (j : Nat) : MeasurableSet {w | T j w ≠ ⊤} :=
    ((hT j) (measurableSet_singleton ⊤)).compl
  have hA0 : MeasurableSet A0 := (hnTop (n+k)).inter ((hW hD).inter (hDiff hB))
  have hA1 : MeasurableSet A1 := (hnTop n).inter (hW hD)
  have hA2 : MeasurableSet A2 := (hnTop k).inter (hY k hB)
  have he := hPfx n k D hD B hB
  change Q (pi ⁻¹' A0) = Q (pi ⁻¹' A1) * Q (pi ⁻¹' A2) at he
  rw [← Measure.map_apply hpi hA0,← Measure.map_apply hpi hA1,← Measure.map_apply hpi hA2,hmap] at he
  exact he
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (L : NNReal → Omega → NNReal) (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hi' : IsIrregularFor P.completion X' 0 (Ici 0) := hirr
  have hm' : IsIndependentlyMarkedMaximumClock P.completion X' L' := by
    obtain ⟨a,ha,M,hM,hTail,hIID,hInd,hPath⟩ := hMarked
    exact ⟨a,ha,fun i w => M i w,fun i B hB => (hM i hB).nullMeasurableSet,
      hTail,hIID,hInd,hPath⟩
  exact intrinsicIrregularContactPrefixRegenerationV1 P.completion X' hX' hi' L' hm'
