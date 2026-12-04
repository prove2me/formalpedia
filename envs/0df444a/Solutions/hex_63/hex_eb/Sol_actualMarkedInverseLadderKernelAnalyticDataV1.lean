-- Prove2me | solution 1 for actualMarkedInverseLadderKernelAnalyticDataV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:25:43.614996+00:00
-- url     : https://prove2.me/submissions/af600010-cd18-4416-96c6-b5f4fd7013d3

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
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_bc.hex_1f.Thm_markedKilledLadderRegenerationFromIntrinsicContactPrefixV1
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

private theorem markedInverseLadderIsInitiallyZeroV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let Y (r : Real) (w : Omega) :=
      ((inverseLocalTime L r.toNNReal w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
    let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
    ∀ᵐ w ∂P, Y 0 w = (0,0) ∧ w ∈ S 0 ∧
      ContinuousWithinAt (fun r => Y r w) (Ici 0) 0 ∧
      ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, w ∈ S r := by
  classical
  dsimp only
  let Y (r : Real) (w : Omega) :=
    ((inverseLocalTime L r.toNNReal w).untopD 0,
      (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
  let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
  obtain ⟨rate,hr,M,hM,hTail,_,_,hCount⟩ := hMarked
  have hm0 : ∀ᵐ w ∂P, 0 < M 0 w := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const (hM 0))).2
    simpa using hTail 0 0
  filter_upwards [hX.2.1,hm0,hCount] with w hx h0 hC
  have hL0 : L 0 w = M 0 w := by
    obtain ⟨hf,hh⟩ := hC 0
    rw [← Set.ncard_eq_toFinset_card _ hf] at hh
    have he : {u : NNReal | 0 < u ∧ u ≤ 0 ∧ X u w = runningMaximum X u w} = ∅ := by
      ext u
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact fun h => (not_lt_of_ge h.2.1) h.1
    rw [he] at hh
    simpa using hh
  have hl0 : 0 < L 0 w := hL0.symm ▸ h0
  have hInv (r : Real) (hr : r.toNNReal < L 0 w) :
      inverseLocalTime L r.toNNReal w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,hr,rfl⟩
  have hLoc (r : Real) (hr : r.toNNReal < L 0 w) : Y r w = (0,0) ∧ w ∈ S r := by
    have he := hInv r hr
    constructor
    · simp [Y,he,runningMaximum,hx]
    · change inverseLocalTime L r.toNNReal w ≠ ⊤
      rw [he]
      exact WithTop.coe_ne_top
  have hz : Y 0 w = (0,0) ∧ w ∈ S 0 := hLoc 0 (by simpa using hl0)
  have hEvent : ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, r.toNNReal < L 0 w := by
    have hmem : Iio (L 0 w) ∈ 𝓝 ((0 : Real).toNNReal) := Iio_mem_nhds (by simpa using hl0)
    exact mem_nhdsWithin_of_mem_nhds <| continuous_real_toNNReal.continuousAt.preimage_mem_nhds hmem
  refine ⟨hz.1,hz.2,?_,hEvent.mono (fun r hr => (hLoc r hr).2)⟩
  change Tendsto (fun r : Real => Y r w) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (Y 0 w))
  rw [hz.1]
  exact (tendsto_const_nhds (x := (0,0))).congr' (hEvent.mono (fun r hr => (hLoc r hr).1.symm))

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Ici 0))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let Y (r : Real) (w : Omega) :=
      ((inverseLocalTime L r.toNNReal w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w).toNNReal)
    let S (r : Real) := {w | inverseLocalTime L r.toNNReal w ≠ ⊤}
    let K (r : Real) := Measure.map (Y r) (P.restrict (S r))
    (∀ r, Measurable (Y r)) ∧ (∀ r, MeasurableSet (S r)) ∧
      (∀ᵐ w ∂P, Y 0 w = (0,0) ∧ w ∈ S 0 ∧
        ContinuousWithinAt (fun r => Y r w) (Ici 0) 0 ∧
        ∀ᶠ r in 𝓝[Ici (0 : ℝ)] 0, w ∈ S r) ∧
      (∀ r, K r univ ≤ 1) ∧
      ∀ s t : Real, 0 ≤ s → 0 ≤ t → K (s+t) =
        Measure.map (fun p : (NNReal × NNReal) × (NNReal × NNReal) => p.1 + p.2)
          ((K s).prod (K t)) := by
  dsimp only
  have hPre := intrinsicIrregularContactPrefixRegenerationV1 P X hX hirr L hMarked
  obtain ⟨G,Z,R,_,hG,hZ,hR,hZY,hRS,hReg⟩ :=
    markedKilledLadderRegenerationFromIntrinsicContactPrefixV1 P X L hX hMarked hPre
  obtain ⟨hY,hS,hK,hConv⟩ :=
    inverseLadderObservableKernelsFromRegenerationV1 P X L hX G Z R hG hZ hR hZY hRS hReg
  refine ⟨fun r => hY r.toNNReal,fun r => hS r.toNNReal,
    markedInverseLadderIsInitiallyZeroV1 P X L hX hMarked,fun r => hK r.toNNReal,?_⟩
  intro s t hs ht
  rw [Real.toNNReal_add hs ht]
  exact hConv s.toNNReal t.toNNReal
