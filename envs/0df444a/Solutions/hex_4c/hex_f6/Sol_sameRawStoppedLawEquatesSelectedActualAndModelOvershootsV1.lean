-- Prove2me | solution 1 for sameRawStoppedLawEquatesSelectedActualAndModelOvershootsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T01:07:35.13198+00:00
-- url     : https://prove2.me/submissions/f95985e3-4f6a-4e48-99f9-6153bff3a532

import Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
import Theorems.hex_12.hex_89.Thm_closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1
import Theorems.hex_5a.hex_4e.Thm_strictNewMaximumRecordHasLaterContactsImmediatelyV1
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_10.hex_2a.Thm_stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
import Theorems.hex_44.hex_ad.Thm_actualAliveLadderPrefixHasExactRealLeftCoordinatesV1
import Theorems.hex_a1.hex_34.Thm_genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1
import Theorems.hex_0e.hex_ca.Thm_selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
import Theorems.hex_75.hex_8d.Thm_genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
import Theorems.hex_96.hex_62.Thm_actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
import Theorems.hex_24.hex_95.Thm_admissibleClockGeometryGivesExactRecordInputsV1

open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false
open scoped NNReal
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05 Kyprianou.Ch07
open scoped NNReal ENNReal Topology Classical

private theorem actualAdmissibleClockHasRegularOrLocallyFiniteRecordGeometryV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∀ᵐ w ∂P,
      (∀ (t : NNReal), 0 < t → ∀ x : ℝ,
        (∀ r < t, runningMaximum X r w ≤ x) → x < runningMaximum X t w →
        ∀ u > t, ∃ v : NNReal, t < v ∧ v < u ∧ X v w = runningMaximum X v w) ∨
      (∀ t : NNReal, {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w}.Finite) := by
  rcases Kyprianou.Ch06.closedEntranceZeroOneWithoutCompleteness P X hX with hReg|hIrr
  · filter_upwards
      [closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1 P X hX hReg,
       realLevyRunningMaximumPathwiseControlsV1 P X hX] with w hG hw
    exact Or.inl (strictNewMaximumRecordHasLaterContactsImmediatelyV1 X w hw.2.1 hw.2.2.1 hG)
  · have hMarked := hLocal.2.2.2.2.2.2.2 hIrr
    obtain ⟨_,_,_,_,_,_,_,hShape⟩ := hMarked
    filter_upwards [hShape] with w hw
    refine Or.inr (fun t => ?_)
    obtain ⟨S,_⟩ := hw t
    exact S.toFinset.finite_toSet.subset fun u hu => S.mem_toFinset.mpr hu

private theorem exactStoppedLawOriginForcesActualInverseClockZeroV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P]
    (L : NNReal → Ω → NNReal)
    (A : Ω → NNReal → WithTop NNReal × WithTop NNReal)
    (B : Γ → NNReal → WithTop NNReal × WithTop NNReal)
    (hA : Measurable A) (hB : Measurable B)
    (hA0 : ∀ w, (A w 0).1 = inverseLocalTime L 0 w)
    (hB0 : Q {w | (B w 0).1 = (0:WithTop NNReal)} = 1)
    (hLaw : P.map A = Q.map B) :
    ∀ᵐ w ∂P, inverseLocalTime L 0 w = (0:WithTop NNReal) := by
  let J : Set (NNReal → WithTop NNReal × WithTop NNReal) :=
    {p | (p 0).1 = (0:WithTop NNReal)}
  have hJ : MeasurableSet J :=
    (measurable_pi_apply (0:NNReal)).fst (measurableSet_singleton _)
  have hEq := congrArg (fun M : Measure (NNReal → WithTop NNReal × WithTop NNReal) => M J) hLaw
  rw [Measure.map_apply hA hJ,Measure.map_apply hB hJ] at hEq
  change P {w | (A w 0).1 = (0:WithTop NNReal)} =
    Q {w | (B w 0).1 = (0:WithTop NNReal)} at hEq
  have h : ∀ᵐ w ∂P, (A w 0).1 = (0:WithTop NNReal) :=
    (mem_ae_iff_prob_eq_one (hJ.preimage hA)).2 (hEq.trans hB0)
  filter_upwards [h] with w hw
  rwa [hA0] at hw

theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    [IsProbabilityMeasure P] [P.IsComplete] [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (hZ : IsBivariateSubordinator Q Z) (hZ0 : ∀ w, Z 0 w = (0,0))
    (hE0 : Q {w | (0:WithTop NNReal) < E w} = 1)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (At As : Set NNReal) (hT : MeasurableSet ((fun z : NNReal => (z:ℝ)) '' At))
    (hS : MeasurableSet ((fun z : NNReal => (z:ℝ)) '' As)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let AP (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let BP (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
      else (⊤,⊤)
    let A (w : Ω) := (D w, AP w)
    let B (w : Γ) := (E w, BP w)
    let f (s : NNReal) (w : Γ) : ℝ := (Z s w).1
    let g (s : NNReal) (w : Γ) : ℝ := (Z s w).2
    let fl (s : NNReal) (w : Γ) := Function.leftLim (fun r => f r w) s
    let gl (s : NNReal) (w : Γ) := Function.leftLim (fun r => g r w) s
    let T := (fun z : NNReal => (z:ℝ)) '' At
    let S := (fun z : NNReal => (z:ℝ)) '' As
    Measurable A → Measurable B → Measure.map A P = Measure.map B Q →
    P {w | let t := passageFiniteTime X (fun _ => ⊤) x w
      let a := lastMaximumContactBeforeUpcrossing X x w
      PassageFinite X (fun _ => ⊤) x w ∧ y < X t w-x ∧ t-a ∈ At ∧ a ∈ As} =
    Q {w | let t := passageFiniteTime g E x w
      PassageFinite g E x w ∧ f t w-fl t w ∈ T ∧ fl t w ∈ S ∧
      x-gl t w ∈ Icc 0 x ∧ y < g t w-x} := by
  classical
  dsimp only
  intro hA hB hLaw
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let AP (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
    else (⊤,⊤)
  let BP (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
    else (⊤,⊤)
  let A (w : Ω) := (D w, AP w)
  let B (w : Γ) := (E w, BP w)
  let f (s : NNReal) (w : Γ) : ℝ := (Z s w).1
  let g (s : NNReal) (w : Γ) : ℝ := (Z s w).2
  let fl (s : NNReal) (w : Γ) := Function.leftLim (fun r => f r w) s
  let gl (s : NNReal) (w : Γ) := Function.leftLim (fun r => g r w) s
  let T := (fun z : NNReal => (z:ℝ)) '' At
  let S := (fun z : NNReal => (z:ℝ)) '' As
  obtain ⟨C,hC,hTest⟩ := stoppedBivariateSelectedCrossingAdmitsRawMeasurableEventV1
    x hx T S (Icc 0 x) (Ioi y) hT hS measurableSet_Icc measurableSet_Ioi
  have hAP : Measurable AP := (hA : Measurable A).snd
  have hBP : Measurable BP := (hB : Measurable B).snd
  have hPathLaw : P.map AP = Q.map BP := by
    have hh := congrArg (Measure.map Prod.snd) hLaw
    rwa [Measure.map_map measurable_snd hA,Measure.map_map measurable_snd hB] at hh
  have hAPzero (w : Ω) : (AP w 0).1 = inverseLocalTime L 0 w := by
    by_cases hw : (0:WithTop NNReal) < D w
    · have hp : AP w 0 = (inverseLocalTime L 0 w,
          ((runningMaximum X ((inverseLocalTime L 0 w).untopD 0) w).toNNReal:WithTop NNReal)) := if_pos hw
      rw [hp]
    · have hp : AP w 0 = (⊤,⊤) := if_neg hw
      have hTop : inverseLocalTime L 0 w = ⊤ := by
        by_contra hNot
        exact hw (((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 0).mpr hNot)
      rw [hp,hTop]
  have hBPzero : Q {w | (BP w 0).1 = (0:WithTop NNReal)} = 1 := by
    rw [← hE0]
    congr 1
    ext w
    by_cases hw : (0:WithTop NNReal) < E w
    · have hb : BP w 0 = (((Z 0 w).1:WithTop NNReal),((Z 0 w).2:WithTop NNReal)) := if_pos hw
      simp [hb,hZ0 w,hw]
    · have hb : BP w 0 = (⊤,⊤) := if_neg hw
      simp [hb,hw,WithTop.top_ne_coe]
  have hStart := exactStoppedLawOriginForcesActualInverseClockZeroV1
    P Q L AP BP hAP hBP hAPzero hBPzero hPathLaw
  have hActEvent : {w | let t := passageFiniteTime X (fun _ => ⊤) x w
      let a := lastMaximumContactBeforeUpcrossing X x w
      PassageFinite X (fun _ => ⊤) x w ∧ y < X t w-x ∧ t-a ∈ At ∧ a ∈ As} =ᵐ[P] A ⁻¹' C := by
    have hCtl := realLevyRunningMaximumPathwiseControlsV1 P X hX
    have hBranch := actualAdmissibleClockHasRegularOrLocallyFiniteRecordGeometryV1 P X F L hX hLocal
    filter_upwards [hStart,hCtl,hBranch,hLocal.2.2.2.1,hX.2.2.2.2] with w h0 hw hBr hLw hP
    apply propext
    obtain ⟨h0X,hR,hBound,hPos,_,_⟩ := hw
    have hGeom := actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
      X L w hBound hLw.2.1 hLw.2.2 hBr
    have hInputs := admissibleClockGeometryGivesExactRecordInputsV1
      X L w h0 h0X hR hBound hLw.2.1 hLw.2.2 hGeom.1 hGeom.2
    have hOrig := selectedOriginalPositiveOvershootIffLivingRealActualLadderRecordV1
      X L w x y hx hy h0X hBound hPos At As (hInputs.1 x) hInputs.2
    have hRaw := hTest (fun s => (inverseLocalTime L s w).untopD 0)
      (fun s => (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      (fun s => ((inverseLocalTimeLeft L s w).untopD 0:NNReal))
      (fun s => sSup {v : ℝ | ∃ r < s,
        v = runningMaximum X ((inverseLocalTime L r w).untopD 0) w}) (D w)
      (fun b hb => actualAliveLadderPrefixHasExactRealLeftCoordinatesV1 X L w hP h0 h0X hPos b hb)
    have hExact : AP w = fun (s : NNReal) => if (s:WithTop NNReal) < D w then
        ((((inverseLocalTime L s w).untopD 0:NNReal):WithTop NNReal),
          ((runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal:WithTop NNReal))
        else (⊤,⊤) := by
      funext s
      by_cases hs : (s:WithTop NNReal) < D w
      · have hn := ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 s).mp hs
        obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hn
        simp only [AP,if_pos hs,← ht,WithTop.untopD_coe]
      · simp only [AP,if_neg hs]
    change _ ↔ (D w,AP w) ∈ C
    rw [hExact]
    exact hOrig.trans hRaw.symm
  have hModEvent : {w | let t := passageFiniteTime g E x w
      PassageFinite g E x w ∧ f t w-fl t w ∈ T ∧ fl t w ∈ S ∧
      x-gl t w ∈ Icc 0 x ∧ y < g t w-x} =ᵐ[Q] B ⁻¹' C := by
    filter_upwards [genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1 Q Z hZ hZ0]
      with w hCut
    apply propext
    have h0G : g 0 w ≤ x := by simpa [g,hZ0 w] using hx.le
    have hMod := genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
      f g fl gl E w x y hy h0G T S
    have hRaw := hTest (fun s => (Z s w).1) (fun s => (Z s w).2)
      (fun s => fl s w) (fun s => gl s w) (E w) (fun b _ => hCut b)
    exact hMod.trans hRaw.symm
  rw [measure_congr hActEvent,measure_congr hModEvent]
  have h := congrArg (fun M => M C) hLaw
  rwa [Measure.map_apply hA hC,Measure.map_apply hB hC] at h
