-- Prove2me | solution 1 for continuousAdmissibleMaximumClocksDifferentFiltrationsProportionalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:57:32.892611+00:00
-- url     : https://prove2.me/submissions/023366e9-bdb9-49c1-ab13-d56613b584e4

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_f1.hex_f7.Thm_Kyprianou_Ch06_WorkerC_conditionedKilledIncrementRegeneration
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_8b.hex_e0.Thm_killedRegenerativeKernelConvolutionV1
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped Topology NNReal Interval ENNReal BigOperators
set_option autoImplicit false

private theorem earlierStopTimeMeasurableAtLaterStop
    {Ω : Type} (F : NNReal → MeasurableSpace Ω) (hF : Monotone F)
    (R T : Ω → WithTop NNReal) (hR : IsStopTime F R) (hT : IsStopTime F T)
    (hRT : ∀ w, R w ≤ T w) :
    @Measurable Ω (WithTop NNReal) (InformationAtStop F T) inferInstance R := by
  letI : MeasurableSpace Ω := InformationAtStop F T
  apply measurable_of_Iic
  intro q
  rcases eq_or_ne q ⊤ with hq | hq
  · simp [hq]
  · obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hq
    subst q
    apply MeasurableSpace.measurableSet_generateFrom
    intro t
    by_cases h : r ≤ t
    · exact (hF h _ (hR r)).inter (hT t)
    · have he : R ⁻¹' Iic (r : WithTop NNReal) ∩ {w | T w ≤ (t : WithTop NNReal)} =
          {w | T w ≤ (t : WithTop NNReal)} := by
        apply inter_eq_right.mpr
        intro w hw
        exact (hRT w).trans (hw.trans (WithTop.coe_le_coe.mpr (le_of_not_ge h)))
      rw [he]
      exact hT t

private theorem continuousAdmissibleClockFullScalarPastRegenerationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (s : NNReal) (A : Set ({r : NNReal // r ≤ s} → WithTop NNReal))
    (hA : MeasurableSet A) (q : Nat → NNReal) (B : Set (Nat → WithTop NNReal))
    (hB : MeasurableSet B) :
    let τ (s : NNReal) (w : Ω) := inverseLocalTime L s w
    let R (s : NNReal) (w : Ω) := (τ s w).untopD 0
    P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A ∧
      (fun n => if τ (s+q n) w = ⊤ then ⊤ else (↑(R (s+q n) w - R s w): WithTop NNReal)) ∈ B} =
      P {w | τ s w ≠ ⊤ ∧ (fun r : {r : NNReal // r ≤ s} => τ r w) ∈ A} *
        P {w | (fun n => τ (q n) w) ∈ B} := by
  dsimp only
  obtain ⟨T,hT,hAE,hReg⟩ :=
    Kyprianou.Ch06.WorkerC.continuousInverseSequenceRegenerationWithoutCompleteness P F X L
      hX hL hCont s
  obtain ⟨G,_,hG,hGe⟩ := Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
    F hL.1 hL.2.1 L hL.2.2.1
  let V (r : {r : NNReal // r ≤ s}) (w : Ω) := min (G (r,w)) (T w)
  have hVstop (r : {r : NNReal // r ≤ s}) : IsStopTime F (V r) := by
    intro t
    have he : {w | V r w ≤ (t : WithTop NNReal)} =
        {w | G (r,w) ≤ (t : WithTop NNReal)} ∪ {w | T w ≤ (t : WithTop NNReal)} := by
      ext w; simp only [V,mem_setOf_eq,mem_union,min_le_iff]
    rw [he]
    exact (hG r t).union (hT t)
  let D : Set Ω := {w | (fun r => V r w) ∈ A}
  have hD : @MeasurableSet Ω (InformationAtStop F T) D := by
    letI : MeasurableSpace Ω := InformationAtStop F T
    apply (measurable_pi_lambda _ _ : Measurable (fun w => fun r => V r w)) hA
    intro r
    exact earlierStopTimeMeasurableAtLaterStop F hL.1.1 (V r) T (hVstop r) hT
      (fun w => min_le_right _ _)
  have he1 : ∀ᵐ w ∂P, w ∈ D ↔ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A := by
    filter_upwards [hAE,hL.2.2.2.1] with w hw hl
    change (fun r => V r w) ∈ A ↔ _
    have hei (r : {r : NNReal // r ≤ s}) : inverseLocalTime L r w ≤ inverseLocalTime L s w := by
      unfold inverseLocalTime
      apply sInf_le_sInf
      apply image_mono
      intro u hu
      exact r.property.trans_lt hu
    have hV : (fun r => V r w) = (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) := by
      funext r
      rw [show V r w = min (G (r,w)) (T w) from rfl,hGe w hl.2.1 r,hw,min_eq_left (hei r)]
    rw [hV]
  have hMeasure1 : P {w | inverseLocalTime L s w ≠ ⊤ ∧ w ∈ D} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A} := by
    apply measure_congr
    filter_upwards [he1] with w hw
    apply propext
    change (_ ∧ w ∈ D) ↔ (_ ∧ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A)
    rw [hw]
  rw [← hMeasure1, ← hReg D hD q B hB]
  apply measure_congr
  filter_upwards [he1] with w hw
  apply propext
  change (_ ∧ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧ _) ↔ (_ ∧ w ∈ D ∧ _)
  rw [hw]

private theorem regularInverseClockRegenerativeScalarVersionsV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∃ (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
      (R : NNReal → Set Ω),
      Monotone G ∧ (∀ t, G t ≤ m) ∧
      (∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t)) ∧
      (∀ t, @MeasurableSet Ω (G t) (R t)) ∧
      Antitone R ∧
      (∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
        (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤)) ∧
      (∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D → ∀ B : Set (NNReal × NNReal),
        MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) := by
  classical
  obtain ⟨U,hU,_,hUe⟩ := Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
    F hL.1 hL.2.1 L hL.2.2.1
  let Bad : Set Ω := {w | ¬ Monotone (fun t => L t w)}
  have hBad : P Bad = 0 := ae_iff.mp (hL.2.2.2.1.mono (fun _ hw => hw.2.1))
  let A₀ := (toMeasurable P Bad)ᶜ
  have hA₀ : MeasurableSet A₀ := (measurableSet_toMeasurable P Bad).compl
  have hGood : ∀ w ∈ A₀, Monotone (fun t => L t w) := by
    intro w hw
    by_contra hc
    exact hw (subset_toMeasurable P Bad hc)
  have hae : ∀ᵐ w ∂P, w ∈ A₀ := by
    apply ae_iff.mpr
    simpa [A₀,measure_toMeasurable] using hBad
  let W (t : NNReal) (w : Ω) := if w ∈ A₀ then U (t,w) else (⊤ : WithTop NNReal)
  have hW (t : NNReal) : Measurable (W t) :=
    (hU.comp (measurable_const.prodMk measurable_id)).ite hA₀ measurable_const
  let E (t : NNReal) (w : Ω) (r : {r : NNReal // r ≤ t}) := W r w
  let G (t : NNReal) := MeasurableSpace.comap (E t) inferInstance
  have hE (t : NNReal) : Measurable (E t) := measurable_pi_lambda _ (fun r => hW r)
  have hEG (t : NNReal) : @Measurable Ω _ (G t) inferInstance (E t) :=
    Measurable.of_comap_le le_rfl
  have hGG : Monotone G := by
    intro a b hab
    have hAB : @Measurable Ω _ (G b) inferInstance (E a) := by
      letI : MeasurableSpace Ω := G b
      change Measurable (E a)
      apply measurable_pi_lambda
      intro r
      exact (measurable_pi_apply (⟨r,r.property.trans hab⟩ : {t : NNReal // t ≤ b})).comp (hEG b)
    exact hAB.comap_le
  let Z (t : NNReal) (w : Ω) := ((W t w).untopD 0, (0:NNReal))
  let R (t : NNReal) := {w | W t w ≠ ⊤}
  have hWG (t : NNReal) : @Measurable Ω _ (G t) inferInstance (W t) :=
    (measurable_pi_apply (⟨t, le_rfl⟩ : {s : NNReal // s ≤ t})).comp (hEG t)
  have hZ (t : NNReal) : @Measurable Ω _ (G t) inferInstance (Z t) :=
    ((WithTop.measurable_untopD 0).comp (hWG t)).prodMk measurable_const
  have hRm (t : NNReal) : @MeasurableSet Ω (G t) (R t) :=
    ((hWG t) (measurableSet_singleton ⊤)).compl
  have hWa : ∀ᵐ w ∂P, ∀ t, W t w = inverseLocalTime L t w := by
    filter_upwards [hae] with w hw
    intro t
    simp only [W,if_pos hw,hUe w (hGood w hw)]
  have hRanti : Antitone R := by
    intro s t hst w hwt
    change W s w ≠ ⊤
    have hmono : W s w ≤ W t w := by
      by_cases hw : w ∈ A₀
      · simp only [W,if_pos hw,hUe w (hGood w hw)]
        unfold inverseLocalTime
        apply sInf_le_sInf
        exact image_mono (fun _ hc => hst.trans_lt hc)
      · simp only [W,if_neg hw,le_refl]
    exact ne_top_of_le_ne_top hwt hmono
  refine ⟨G,Z,R,hGG,(fun t => (hE t).comap_le),hZ,hRm,hRanti,
    hWa.mono (fun w hw r => ?_),?_⟩
  · simp [Z,R,hw]
  intro s t D hD B hB
  obtain ⟨A,hA,hAe⟩ := MeasurableSpace.measurableSet_comap.mp hD
  let C : Set (Nat → WithTop NNReal) :=
    {x | x 0 ≠ ⊤ ∧ ((x 0).untopD 0, (0:NNReal)) ∈ B}
  have hC : MeasurableSet C := by
    have hv : Measurable (fun x : Nat → WithTop NNReal => x 0) := measurable_pi_apply 0
    have hm : Measurable (fun x : Nat → WithTop NNReal => ((x 0).untopD 0, (0:NNReal))) :=
      ((WithTop.measurable_untopD 0).comp hv).prodMk measurable_const
    exact (hv (measurableSet_singleton (⊤ : WithTop NNReal))).compl.inter (hm hB)
  have hreg := continuousAdmissibleClockFullScalarPastRegenerationV1 P F X L hX hL hCont
    s A hA (fun _ => t) C hC
  dsimp only at hreg
  have hPrefix (w : Ω) (hw : ∀ r, W r w = inverseLocalTime L r w) :
      w ∈ D ↔ (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A := by
    rw [← hAe]
    change E s w ∈ A ↔ _
    simp only [E,hw]
  have h1 : P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧
        (fun n : Nat => if inverseLocalTime L (s+t) w = ⊤ then ⊤
          else (↑((inverseLocalTime L (s+t) w).untopD 0 -
            (inverseLocalTime L s w).untopD 0) : WithTop NNReal)) ∈ C} := by
    apply measure_congr
    filter_upwards [hWa] with w hw
    have hMon : inverseLocalTime L s w ≤ inverseLocalTime L (s+t) w := by
      unfold inverseLocalTime
      apply sInf_le_sInf
      exact image_mono (fun _ h => (le_self_add : s ≤ s+t).trans_lt h)
    apply propext
    change ((w ∈ D ∧ W (s+t) w ≠ ⊤) ∧ Z (s+t) w - Z s w ∈ B) ↔
      (inverseLocalTime L s w ≠ ⊤ ∧
        (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A ∧
        (fun _ : Nat => if inverseLocalTime L (s+t) w = ⊤ then ⊤
          else (↑((inverseLocalTime L (s+t) w).untopD 0 -
            (inverseLocalTime L s w).untopD 0) : WithTop NNReal)) ∈ C)
    by_cases ht : inverseLocalTime L (s+t) w = ⊤
    · simp [Z,hw,ht,C]
    · have hs := ne_top_of_le_ne_top ht hMon
      let d := (inverseLocalTime L (s+t) w).untopD 0 - (inverseLocalTime L s w).untopD 0
      have hCt : (fun _ : Nat => if inverseLocalTime L (s+t) w = ⊤ then ⊤
          else (↑d : WithTop NNReal)) ∈ C ↔ (d,(0:NNReal)) ∈ B := by
        rw [if_neg ht]
        change ((↑d : WithTop NNReal) ≠ ⊤ ∧ ((↑d : WithTop NNReal).untopD 0,0) ∈ B) ↔ _
        simpa only [WithTop.untopD_coe] using (and_iff_right (WithTop.coe_ne_top : (↑d : WithTop NNReal) ≠ ⊤))
      rw [hCt]
      simp only [Z,hw,ht,hs,hPrefix w hw,Prod.mk_sub_mk,tsub_zero,and_true,true_and]
      change ((_ ∧ inverseLocalTime L (s+t) w ≠ ⊤) ∧ (d,(0:NNReal)) ∈ B) ↔ _
      tauto
  have h2 : P (D ∩ R s) = P {w | inverseLocalTime L s w ≠ ⊤ ∧
      (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A} := by
    apply measure_congr
    filter_upwards [hWa] with w hw
    apply propext
    change (w ∈ D ∧ W s w ≠ ⊤) ↔ (inverseLocalTime L s w ≠ ⊤ ∧
      (fun r : {r : NNReal // r ≤ s} => inverseLocalTime L r w) ∈ A)
    rw [hw,hPrefix w hw,and_comm]
  have h3 : P (R t ∩ Z t ⁻¹' B) = P {w | (fun _ : Nat => inverseLocalTime L t w) ∈ C} := by
    apply measure_congr
    filter_upwards [hWa] with w hw
    apply propext
    change (W t w ≠ ⊤ ∧ Z t w ∈ B) ↔ (fun _ : Nat => inverseLocalTime L t w) ∈ C
    simp [Z,hw,C]
  rw [h1,h2,h3]
  exact hreg

private theorem killedRegenerativeScalarLaplaceRateV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : ∀ r, G r ≤ m)
    (hZ : ∀ r, @Measurable Ω (NNReal × NNReal) (G r) inferInstance (Z r))
    (hR : ∀ r, @MeasurableSet Ω (G r) (R r))
    (hAdd : ∀ s t, ∀ᵐ w ∂P, w ∈ R (s+t) →
      Z s w + (Z (s+t) w - Z s w) = Z (s+t) w)
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (h0 : ∀ᵐ w ∂P, Z 0 w = (0,0) ∧ w ∈ R 0 ∧
      ContinuousWithinAt (fun t : ℝ => Z t.toNNReal w) (Ici 0) 0 ∧
      ∀ᶠ t : ℝ in 𝓝[Ici (0:ℝ)] 0, w ∈ R t.toNNReal) :
    ∃ φ : ℝ → ℝ, (∀ t : NNReal, P (R t) ≠ 0) ∧
      ∀ (q : ℝ), 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q) := by
  let Y (r : ℝ) := Z r.toNNReal
  let S (r : ℝ) := R r.toNNReal
  have hYm (r : ℝ) : Measurable (Y r) := (hZ _).mono (hG _) le_rfl
  have hSm (r : ℝ) : MeasurableSet (S r) := hG _ _ (hR _)
  have hInit : ∀ᵐ w ∂P, Y 0 w = (0,0) ∧ w ∈ S 0 ∧
      ContinuousWithinAt (fun t : ℝ => Y t w) (Ici 0) 0 ∧
      ∀ᶠ t : ℝ in 𝓝[Ici (0:ℝ)] 0, w ∈ S t := by
    simpa [Y,S] using h0
  have hConv := (killedRegenerativeKernelConvolutionV1 P G Z R hG hZ hR hAdd hReg).2
  have hCv (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      Measure.map (Y (s+t)) (P.restrict (S (s+t))) =
        Measure.map (fun z : (NNReal × NNReal) × (NNReal × NNReal) => z.1 + z.2)
          ((Measure.map (Y s) (P.restrict (S s))).prod
            (Measure.map (Y t) (P.restrict (S t)))) := by
    simpa only [Y,S,Real.toNNReal_add hs ht] using hConv s.toNNReal t.toNNReal
  obtain ⟨hFin,hMass,hZero,hTime,hMult,hTest⟩ :=
    survivingBivariateLawKernelAnalyticInputsV1 P Y S hYm hSm hInit hCv
  obtain ⟨k,hk,_,_⟩ :=
    bivariateLaplaceSubprobabilitySemigroupExponentV1 _ hFin hMass hZero _ (fun _ _ => rfl)
      hTime (fun p _ _ => hMult p)
  let φ (q : ℝ) := (k (q:ℂ) 0).re
  have hPhi (q : ℝ) (hq : 0 ≤ q) (t : NNReal) :
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q) := by
    let f (w : Ω) := Real.exp (-q * ((Z t w).1:ℝ))
    have ht : 0 ≤ (t:ℝ) := t.2
    have hEs₀ := hk ((q:ℂ),0) (by simpa) (by simp) (t:ℝ) ht
    have hT := hTest ((q:ℂ),0) (t:ℝ) ht
    have hEs := hT.symm.trans hEs₀
    simp only [Y,S,Real.toNNReal_coe] at hEs
    rw [integral_indicator (hG t _ (hR t))] at hEs
    have hE : (↑(∫ w, f w ∂P.restrict (R t)):ℂ) =
        Complex.exp (-(↑(t:ℝ):ℂ) * k (q:ℂ) 0) := by
      rw [← integral_complex_ofReal]
      rw [← hEs]
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [f]
      simp [Complex.ofReal_exp]
    have hn := congrArg norm hE
    rw [Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun w => (Real.exp_pos _).le)),
      Complex.norm_exp] at hn
    simpa [f,φ,Complex.mul_re,Complex.neg_re] using hn
  refine ⟨φ,?_,hPhi⟩
  intro t hzero
  have ht := hPhi 0 le_rfl t
  rw [Measure.restrict_eq_zero.mpr hzero] at ht
  simp only [integral_zero_measure] at ht
  exact (Real.exp_ne_zero _) ht.symm

private theorem positiveLadderEpochLaplaceRateDivergesV1
    (μ : Measure NNReal) [IsFiniteMeasure μ] (hμ : μ {0} = 0)
    (s : ℝ) (hs : 0 < s) (φ : ℝ → ℝ)
    (hE : ∀ q : ℝ, 0 ≤ q → (∫ y, Real.exp (-q * (y:ℝ)) ∂μ) = Real.exp (-s * φ q)) :
    Tendsto φ atTop atTop := by
  have hY : ∀ᵐ y : NNReal ∂μ, 0 < y := by
    apply ae_iff.mpr
    simpa [show {y : NNReal | ¬ 0 < y} = {0} by ext y; simp [nonpos_iff_eq_zero] ] using hμ
  have hL : Tendsto (fun q : ℝ => ∫ y, Real.exp (-q * (y:ℝ)) ∂μ) atTop (𝓝 0) := by
    suffices Tendsto (fun q : ℝ => ∫ y, Real.exp (-q * (y:ℝ)) ∂μ) atTop
        (𝓝 (∫ _ : NNReal, (0:ℝ) ∂μ)) by simpa using this
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
    · exact Eventually.of_forall (fun q => by fun_prop)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
      exact Eventually.of_forall (fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) y.2)
    · exact integrable_const _
    · filter_upwards [hY] with y hy
      have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
      have hNeg : Tendsto (fun q : ℝ => -q * (y:ℝ)) atTop atBot := by
        simpa only [neg_mul,Function.comp_def,id_eq] using
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hy')
      exact Real.tendsto_exp_atBot.comp hNeg
  apply tendsto_atTop.mpr
  intro B
  have hU : ∀ᶠ q : ℝ in atTop, (∫ y, Real.exp (-q*(y:ℝ)) ∂μ) < Real.exp (-s*B) :=
    hL.eventually_lt_const (Real.exp_pos _)
  filter_upwards [eventually_ge_atTop (0:ℝ),hU] with q hq hu
  rw [hE q hq,Real.exp_lt_exp] at hu
  nlinarith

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

private theorem continuousAdmissibleClockScalarRateKitV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∃ (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
      (R : NNReal → Set Ω) (φ : ℝ → ℝ),
      Monotone G ∧ (∀ t, G t ≤ m) ∧
      (∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t)) ∧
      (∀ t, @MeasurableSet Ω (G t) (R t)) ∧
      Antitone R ∧
      (∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
        (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤)) ∧
      (∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D → ∀ B : Set (NNReal × NNReal),
        MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B)) ∧
      (∀ t : NNReal, P (R t) ≠ 0) ∧
      (∀ (q : ℝ), 0 ≤ q → ∀ t : NNReal,
        (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q)) ∧
      Tendsto φ atTop atTop := by
  obtain ⟨G,Z,R,hGG,hGm,hZ,hR,hAnti,hAE,hReg⟩ :=
    regularInverseClockRegenerativeScalarVersionsV1 P F X L hX hL hCont
  have hAdd (s t : NNReal) : ∀ᵐ w ∂P, w ∈ R (s+t) →
      Z s w + (Z (s+t) w - Z s w) = Z (s+t) w := by
    filter_upwards [hAE] with w hw ht
    have hx : inverseLocalTime L s w ≤ inverseLocalTime L (s+t) w :=
      (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
      (le_self_add : s ≤ s+t)
    have hf := (hw (s+t)).2.mp ht
    have hs := ne_top_of_le_ne_top hf hx
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hs
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hf
    rw [← hu,← hv,WithTop.coe_le_coe] at hx
    rw [(hw s).1,(hw (s+t)).1,← hu,← hv,WithTop.untopD_coe,WithTop.untopD_coe]
    exact add_tsub_cancel_of_le (show ((u,0):(NNReal × NNReal)) ≤ (v,0) from ⟨hx,le_rfl⟩)
  have hSup := hL.2.2.2.1.mono (fun _ h => h.2)
  have hInit (w : Ω) (hw : ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0)) :
      (fun t : ℝ => Z t.toNNReal w) =
        fun t : ℝ => ((inverseLocalTime L t.toNNReal w).untopD 0,0) := funext (fun t => hw _)
  have h0 : ∀ᵐ w ∂P, Z 0 w = (0,0) ∧ w ∈ R 0 ∧
      ContinuousWithinAt (fun t : ℝ => Z t.toNNReal w) (Ici 0) 0 ∧
      ∀ᶠ t : ℝ in 𝓝[Ici (0:ℝ)] 0, w ∈ R t.toNNReal := by
    have hh := continuousInverseLadderIsInitiallyContinuousV1 P X L hX hSup
    dsimp only at hh
    filter_upwards [hAE,hh] with w hw hu
    have h00 : (inverseLocalTime L 0 w).untopD 0 = 0 := by
      simpa only [Real.toNNReal_zero] using congrArg Prod.fst hu.1
    have hR0 : w ∈ R 0 := (hw 0).2.mpr (by simpa only [Real.toNNReal_zero] using hu.2.1)
    have hC : ContinuousWithinAt (fun t : ℝ => (inverseLocalTime L t.toNNReal w).untopD 0)
        (Ici 0) 0 := continuous_fst.continuousAt.comp_continuousWithinAt hu.2.2.1
    refine ⟨by rw [(hw 0).1,h00],hR0,?_,hu.2.2.2.mono (fun t ht => (hw t.toNNReal).2.mpr ht)⟩
    rw [hInit w (fun r => (hw r).1)]
    exact hC.prodMk continuousWithinAt_const
  obtain ⟨φ,hPos,hPhi⟩ := killedRegenerativeScalarLaplaceRateV1 P G Z R hGm hZ hR hAdd hReg h0
  refine ⟨G,Z,R,φ,hGG,hGm,hZ,hR,hAnti,hAE,hReg,hPos,hPhi,?_⟩
  let μ := Measure.map (fun w => (Z 1 w).1) (P.restrict (R 1))
  have hZ1 : Measurable (fun w => (Z 1 w).1) := ((hZ 1).mono (hGm 1) le_rfl).fst
  have hμ : μ {0} = 0 := by
    dsimp only [μ]
    rw [Measure.map_apply hZ1 (measurableSet_singleton 0),
      Measure.restrict_apply (hZ1 (measurableSet_singleton 0)),← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hAE,hCont,hSup] with w hw hc hs
    apply propext
    constructor
    · rintro ⟨hZ0,hr⟩
      have hu := (hw 1).2.mp hr
      obtain ⟨u,he⟩ := WithTop.ne_top_iff_exists.mp hu
      have hz : u = 0 := by
        change (Z 1 w).1 = 0 at hZ0
        rw [(hw 1).1,← he,WithTop.untopD_coe] at hZ0
        exact hZ0
      have ht := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hs.1 hc.1 hc.2 1 u he.symm).1
      rw [hz,hc.2] at ht
      exact (zero_ne_one ht).elim
    · intro he; exact (show w ∈ (∅ : Set Ω) from he).elim
  apply positiveLadderEpochLaplaceRateDivergesV1 μ hμ 1 zero_lt_one φ
  intro q hq
  dsimp only [μ]
  rw [integral_map hZ1.aemeasurable (by fun_prop)]
  simpa using hPhi q hq 1

private theorem survivingRegenerativeMeshPairwiseIndependentV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (H : NNReal) (k : ℕ) (a b : Fin k → NNReal)
    (hab : ∀ i, a i ≤ b i) (hH : ∀ i, b i ≤ H)
    (hSep : ∀ i j, i < j → b i ≤ a j) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let J (i : Fin k) (w : Ω) := Z (b i) w - Z (a i) w
    IsProbabilityMeasure Q ∧ Pairwise (fun i j => IndepFun (J i) (J j) Q) ∧
      ∀ i, Q.map (J i) = ((P (R (b i-a i)))⁻¹ • P.restrict (R (b i-a i))).map (Z (b i-a i)) := by
  dsimp only
  let Q := (P (R H))⁻¹ • P.restrict (R H)
  let J (i : Fin k) (w : Ω) := Z (b i) w - Z (a i) w
  have hZG (u v : NNReal) (h : u ≤ v) :
      @Measurable Ω _ (G v) inferInstance (Z u) := (hZ u).mono (hG h) le_rfl
  have hZ0 (u : NNReal) : Measurable (Z u) := (hZ u).mono (hGm u) le_rfl
  have hJ (i : Fin k) : @Measurable Ω _ (G (b i)) inferInstance (J i) :=
    (((hZ (b i)).fst).sub (hZG (a i) (b i) (hab i)).fst).prodMk
      (((hZ (b i)).snd).sub (hZG (a i) (b i) (hab i)).snd)
  have hJ0 (i : Fin k) : Measurable (J i) := (hJ i).mono (hGm _) le_rfl
  obtain ⟨hQ,hCond⟩ := Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration
    P G Z R hG hGm hZ hR hAnti hPos hReg H
  letI : IsProbabilityMeasure Q := hQ
  have hC (i : Fin k) (D : Set Ω) (hD : @MeasurableSet Ω (G (a i)) D)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      Q (D ∩ J i ⁻¹' B) =
        Q D * ((P (R (b i-a i)))⁻¹ * P (R (b i-a i) ∩ Z (b i-a i) ⁻¹' B)) := by
    have hle : a i + (b i-a i) ≤ H := by rw [add_tsub_cancel_of_le (hab i)]; exact hH i
    change Q (D ∩ {w | Z (b i) w - Z (a i) w ∈ B}) = _
    simpa only [Q,add_tsub_cancel_of_le (hab i)] using
      (hCond (a i) (b i-a i) hle D hD B hB)
  have hM (i : Fin k) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      Q (J i ⁻¹' B) = (P (R (b i-a i)))⁻¹ * P (R (b i-a i) ∩ Z (b i-a i) ⁻¹' B) := by
    simpa using hC i univ (@MeasurableSet.univ Ω (G (a i))) B hB
  refine ⟨hQ,?_,?_⟩
  · have hSepInd (i j : Fin k) (hij : i < j) : IndepFun (J i) (J j) Q := by
      apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro A B hA hB
      have hAi : @MeasurableSet Ω (G (a j)) (J i ⁻¹' A) :=
        hG (hSep i j hij) _ ((hJ i) hA)
      rw [hC j _ hAi B hB,← hM j B hB]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hSepInd i j h
    · exact (hSepInd j i h).symm
  · intro i
    ext B hB
    rw [Measure.map_apply (hJ0 i) hB, Measure.map_apply (hZ0 _) hB,
        hM i B hB, Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ((hZ0 _) hB),inter_comm]

private theorem conditionedSurvivalLaplaceSubtractsKillingRateV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (R : NNReal → Set Ω) (hR : ∀ t, MeasurableSet (R t))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q)) :
    (∀ q : ℝ, 0 ≤ q → φ 0 ≤ φ q) ∧
    ∀ (q : ℝ), 0 ≤ q → ∀ t : NNReal,
      (∫ w, Real.exp (-q * ((Z t w).1:ℝ)) ∂((P (R t))⁻¹ • P.restrict (R t))) =
        Real.exp (-(t:ℝ) * (φ q-φ 0)) := by
  have hMu (t : NNReal) : (P (R t)).toReal = Real.exp (-(t:ℝ) * φ 0) := by
    have he := hφ 0 le_rfl t
    simpa [Measure.real,Measure.restrict_apply (hR t)] using he
  refine ⟨?_,?_⟩
  · intro q hq
    let f (w : Ω) := Real.exp (-q * ((Z 1 w).1:ℝ))
    have hb : ∀ w, f w ≤ 1 := fun w =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (Z 1 w).1.2)
    have hint : (∫ w in R 1, f w ∂P) ≤ ∫ _ : Ω in R 1, (1 : ℝ) ∂P :=
      integral_mono_of_nonneg (.of_forall (fun _ => (Real.exp_pos _).le))
        (integrable_const _) (.of_forall hb)
    have hh := hφ q hq 1
    rw [show (∫ w in R 1, f w ∂P) = Real.exp (-(↑(1:NNReal):ℝ) * φ q) from hh] at hint
    have hz := hφ 0 le_rfl 1
    simp only [neg_zero,zero_mul,Real.exp_zero] at hz
    rw [hz,Real.exp_le_exp] at hint
    simp at hint
    exact hint
  · intro q hq t
    rw [integral_smul_measure,ENNReal.toReal_inv,hMu,hφ q hq]
    rw [smul_eq_mul,← Real.exp_neg,← Real.exp_add]
    congr 1
    ring

private theorem dyadicSamplesFillClosedRightContinuousRangeV1
    (p : ℝ → ℝ) (s : ℝ) (hs : 0 < s)
    (hP : ∀ r ∈ Icc (0:ℝ) s, ContinuousWithinAt p (Ici r) r) :
    let R (n : ℕ) := (fun i : ℕ => p (s*(i:ℝ)/(2:ℝ)^n)) '' Iic ((2:ℕ)^n)
    Monotone R ∧ closure (⋃ n, R n) = closure (p '' Icc 0 s) := by
  dsimp only
  let R (n : ℕ) := (fun i : ℕ => p (s*(i:ℝ)/(2:ℝ)^n)) '' Iic ((2:ℕ)^n)
  change Monotone R ∧ closure (⋃ n, R n) = closure (p '' Icc 0 s)
  refine ⟨monotone_nat_of_le_succ ?_,?_⟩
  · intro n y hy
    obtain ⟨i,hi,rfl⟩ := hy
    refine ⟨i*2,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul_right _ hi
    · congr 1
      push_cast
      rw [pow_succ]
      field_simp
  · apply Subset.antisymm
    · apply closure_mono
      intro y hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨i,hi,rfl⟩ := hn
      have hii : (i:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show i ≤ (2:ℕ)^n from hi)
      have hp : 0 < (2:ℝ)^n := by positivity
      refine ⟨_,⟨by positivity,?_⟩,rfl⟩
      apply (div_le_iff₀ hp).mpr
      exact mul_le_mul_of_nonneg_left hii hs.le
    · apply closure_minimal _ isClosed_closure
      rintro y ⟨r,hr,rfl⟩
      by_cases hre : r = s
      · subst r
        apply subset_closure
        apply mem_iUnion.mpr
        exact ⟨0,1,by simp,by simp⟩
      · have hrs : r < s := lt_of_le_of_ne hr.2 hre
        apply mem_closure_iff_nhds.mpr
        intro O hO
        have hpull : p ⁻¹' O ∈ 𝓝[Ici r] r := (hP r hr).tendsto hO
        obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hpull
        have hAt : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        obtain ⟨N,hN⟩ : ∃ n : ℕ, s/ε < (2:ℝ)^n :=
          ((tendsto_atTop.mp hAt (s/ε+1)).mono (fun n hn => lt_of_lt_of_le (by linarith) hn)).exists
        let d : ℝ := (2:ℝ)^N
        have hd : 0 < d := by dsimp [d]; positivity
        let j : ℕ := ⌊(r*d/s)⌋₊ + 1
        have hf : 0 ≤ r*d/s := div_nonneg (mul_nonneg hr.1 hd.le) hs.le
        have hj : j ≤ (2:ℕ)^N := by
          change ⌊(r*d/s)⌋₊ + 1 ≤ (2:ℕ)^N
          apply Nat.succ_le_of_lt
          apply (Nat.floor_lt hf).mpr
          have he : ((2^N : ℕ):ℝ) = d := by simp [d]
          rw [he,div_lt_iff₀ hs]
          nlinarith
        have hjlo : r < s*(j:ℝ)/d := by
          have hjj := Nat.lt_floor_add_one (r*d/s)
          apply (lt_div_iff₀ hd).mpr
          dsimp [j]
          push_cast
          have he := (div_lt_iff₀ hs).mp hjj
          linarith [mul_comm s ((↑⌊r*d/s⌋₊:ℝ)+1)]
        have hjhi : s*(j:ℝ)/d < r+ε := by
          have hF := Nat.floor_le hf
          have hsd : s < ε*d := by
            have h' := (div_lt_iff₀ hε).mp hN
            simpa [d,mul_comm] using h'
          apply (div_lt_iff₀ hd).mpr
          have hS := mul_le_mul_of_nonneg_right hF hs.le
          rw [div_mul_cancel₀ _ hs.ne'] at hS
          dsimp only [j]
          push_cast
          nlinarith
        let z := s*(j:ℝ)/d
        have hz : z ∈ Metric.ball r ε ∩ Ici r := by
          refine ⟨?_,hjlo.le⟩
          change dist z r < ε
          rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hjlo)]
          linarith
        refine ⟨p z,hsub hz,?_⟩
        exact mem_iUnion.mpr ⟨N,j,hj,rfl⟩

private theorem finiteChronologicalRangeEstimatorMeshIdentityV1
    (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) (q : ℝ) :
    let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
    (∫ x in p 0..p n, q * Real.exp (-q * (x - g x))) =
      ∑ i ∈ Finset.range n, (1 - Real.exp (-q * (p (i+1) - p i))) := by
  dsimp only
  let g (x : ℝ) := sSup ((p '' Iic n) ∩ Iio x)
  let f (x : ℝ) := q * Real.exp (-q * (x - g x))
  change (∫ x in p 0..p n, f x) = _
  have hcell (i : ℕ) (hi : i < n) :
      EqOn f (fun x => q * Real.exp (-q * (x - p i))) (Ι (p i) (p (i+1))) := by
    intro x hx
    rw [uIoc_of_le (hp (Nat.le_succ i))] at hx
    have hg : g x = p i := by
      apply le_antisymm
      · apply csSup_le
        · exact ⟨p i,⟨i,hi.le,rfl⟩,hx.1⟩
        · intro z hz
          obtain ⟨⟨j,_,rfl⟩,hj⟩ := hz
          have hji : j ≤ i := by
            by_contra! hc
            exact (not_lt_of_ge (hx.2.trans (hp hc))) hj
          exact hp hji
      · apply le_csSup ⟨x,fun _ h => h.2.le⟩
        exact ⟨⟨i,hi.le,rfl⟩,hx.1⟩
    simp [f,hg]
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i+1)) := by
    have hC : Continuous (fun x => q * Real.exp (-q * (x - p i))) := by fun_prop
    exact (hC.intervalIntegrable _ _).congr (hcell i hi).symm
  rw [← intervalIntegral.sum_integral_adjacent_intervals hInt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall (hcell i (Finset.mem_range.mp hi)))]
  have hD (x : ℝ) : HasDerivAt (fun u => -Real.exp (-q * (u - p i)))
      (q * Real.exp (-q * (x-p i))) x := by
    have hh : HasDerivAt (fun u : ℝ => -q * (u - p i)) (-q) x := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id x).sub_const (p i)).const_mul (-q))
    convert hh.exp.neg using 1 <;> try rfl
    ring
  calc
    _ = -(Real.exp (-q * (p (i+1)-p i))) - (-(Real.exp (-q * (p i-p i)))) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p i) (b := p (i+1))
        (f := fun u : ℝ => -Real.exp (-q * (u-p i)))
        (fun x _ => hD x)
        ((show Continuous (fun x => q * Real.exp (-q * (x-p i))) from by fun_prop).intervalIntegrable _ _)
    _ = _ := by simp [sub_eq_add_neg,add_comm]

private theorem strictPrefixSupOfIncreasingDenseRangeApproximationV1
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => sSup (R n ∩ Iio x)) atTop
      (𝓝 (sSup (closure (⋃ n, R n) ∩ Iio x))) := by
  let S := closure (⋃ n, R n)
  let g (n : ℕ) := sSup (R n ∩ Iio x)
  let G := sSup (S ∩ Iio x)
  have hSbd : BddAbove (S ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRbd (n : ℕ) : BddAbove (R n ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRne (n : ℕ) : (R n ∩ Iio x).Nonempty := ⟨0,h0 n,hx⟩
  have hSne : (S ∩ Iio x).Nonempty := ⟨0,subset_closure (mem_iUnion.mpr ⟨0,h0 0⟩),hx⟩
  have hSub (n : ℕ) : R n ∩ Iio x ⊆ S ∩ Iio x := fun y hy =>
    ⟨subset_closure (mem_iUnion.mpr ⟨n,hy.1⟩),hy.2⟩
  have hg (n m : ℕ) (hnm : n ≤ m) : g n ≤ g m :=
    csSup_le_csSup (hRbd m) (hRne n) (fun _ hy => ⟨hR hnm hy.1,hy.2⟩)
  have hgG (n : ℕ) : g n ≤ G := csSup_le_csSup hSbd (hRne n) (hSub n)
  change Tendsto g atTop (𝓝 G)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hay⟩ := exists_lt_of_lt_csSup hSne ha
    have hyO : y ∈ Ioo a x := ⟨hay,hy.2⟩
    have hyN : Ioo a x ∈ 𝓝 y := isOpen_Ioo.mem_nhds hyO
    have hyC : y ∈ closure (⋃ n, R n) := hy.1
    obtain ⟨z,hzO,hzR⟩ := mem_closure_iff_nhds.mp hyC (Ioo a x) hyN
    obtain ⟨n,hn⟩ := mem_iUnion.mp hzR
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hzO.1.trans_le ((le_csSup (hRbd n) ⟨hn,hzO.2⟩).trans (hg n m hm))
  · intro a ha
    exact Eventually.of_forall (fun n => (hgG n).trans_lt ha)

private theorem strictPrefixSupMonotonePositiveRange
    (R : Set ℝ) (h0 : 0 ∈ R) (hR : R ⊆ Ici 0) :
    Monotone (fun x : ℝ => sSup (R ∩ Iio x)) := by
  intro x y hxy
  change sSup (R ∩ Iio x) ≤ sSup (R ∩ Iio y)
  have hSame (z : ℝ) (hz : z ≤ 0) : R ∩ Iio z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (not_lt_of_ge (hz.trans (hR hv.1))) hv.2
  have hBdd (z : ℝ) : BddAbove (R ∩ Iio z) := ⟨z,fun _ hv => hv.2.le⟩
  by_cases hx : 0 < x
  · exact csSup_le_csSup (hBdd y) ⟨0,h0,hx⟩ (fun _ hz => ⟨hz.1,hz.2.trans_le hxy⟩)
  · rw [hSame x (le_of_not_gt hx),Real.sSup_empty]
    by_cases hy : 0 < y
    · exact le_csSup (hBdd y) ⟨h0,hy⟩
    · rw [hSame y (le_of_not_gt hy),Real.sSup_empty]

private theorem chronologicalRangeEstimatorLimitFromIncreasingRangesV1
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (hPos : ∀ n, R n ⊆ Ici 0) (b q : ℝ) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    Tendsto (fun n => ∫ x in 0..b,
      q * Real.exp (-q * (x - sSup (R n ∩ Iio x)))) atTop
      (𝓝 (∫ x in 0..b, q * Real.exp (-q * (x - sSup (closure (⋃ n, R n) ∩ Iio x))))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => q)
  · exact Eventually.of_forall (fun n => by
      have hm := (strictPrefixSupMonotonePositiveRange (R n) (h0 n) (hPos n)).measurable
      exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.sub hm)))).aestronglyMeasurable))
  · exact Eventually.of_forall (fun n => Eventually.of_forall (fun x hx => by
      rw [uIoc_of_le hb] at hx
      have hm : sSup (R n ∩ Iio x) ≤ x :=
        csSup_le ⟨0,h0 n,hx.1⟩ (fun _ h => h.2.le)
      have hq' : -q * (x-sSup (R n ∩ Iio x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr hm)
      rw [Real.norm_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr hq')))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun x hx => by
      rw [uIoc_of_le hb] at hx
      have hc : Continuous (fun z : ℝ => q * Real.exp (-q * (x-z))) := by fun_prop
      exact hc.continuousAt.tendsto.comp (strictPrefixSupOfIncreasingDenseRangeApproximationV1 R hR h0 x hx.1))

private theorem independentBoundedMeshLimitSquaredErrorV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ → ℕ) (W : ∀ n : ℕ, Fin (k n) → Ω → ℝ)
    (hW : ∀ n i, Measurable (W n i))
    (hB : ∀ n i, ∀ᵐ w ∂P, 0 ≤ W n i w ∧ W n i w ≤ 1)
    (hI : ∀ n, Pairwise (fun i j : Fin (k n) => IndepFun (W n i) (W n j) P))
    (A : Ω → ℝ) (m : ℝ)
    (hA : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, W n i w) atTop (𝓝 (A w)))
    (hM : Tendsto (fun n => ∑ i, ∫ w, W n i w ∂P) atTop (𝓝 m))
    (hbound : ∀ n, (∑ i, ∫ w, W n i w ∂P) ≤ m) :
    (∫⁻ w, ENNReal.ofReal ((A w - m)^2) ∂P) ≤ ENNReal.ofReal m := by
  let U (n : ℕ) (w : Ω) := ∑ i, W n i w
  let M (n : ℕ) := ∑ i, ∫ w, W n i w ∂P
  have hWL (n : ℕ) (i : Fin (k n)) : MemLp (W n i) 2 P :=
    MemLp.of_bound (hW n i).aestronglyMeasurable 1
      ((hB n i).mono (fun w hw => by simpa [Real.norm_of_nonneg hw.1] using hw.2))
  have hUL (n : ℕ) : MemLp (U n) 2 P := by
    convert memLp_finsetSum Finset.univ (fun i _ => hWL n i) using 1
  have hMEq (n : ℕ) : (∫ w, U n w ∂P) = M n := by
    simpa [U,M] using (integral_finsetSum (μ := P) Finset.univ
      (fun i _ => (hWL n i).integrable (by norm_num)))
  have hVar (n : ℕ) (i : Fin (k n)) : variance (W n i) P ≤ ∫ w, W n i w ∂P := by
    rw [variance_eq_sub (hWL n i)]
    have hi := (hWL n i).integrable (by norm_num)
    have hS : ∫ w, (W n i w)^2 ∂P ≤ ∫ w, W n i w ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) hi
        ((hB n i).mono (fun w hw => by nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]))
    exact (sub_le_self _ (sq_nonneg _)).trans hS
  have hFS (n : ℕ) : variance (U n) P ≤ M n := by
    have hv : variance (∑ i, W n i) P = ∑ i, variance (W n i) P :=
      IndepFun.variance_sum (fun i _ => hWL n i) (fun i _ j _ h => hI n h)
    have hu : (∑ i, W n i) = U n := by ext w; simp [U,Finset.sum_apply]
    rw [← hu,hv]
    exact Finset.sum_le_sum (fun i _ => hVar n i)
  let f (n : ℕ) (w : Ω) := ENNReal.ofReal ((U n w - M n)^2)
  have hf : ∀ n, AEMeasurable (f n) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (((hUL n).aemeasurable.sub_const _).pow_const _)
  have hF (n : ℕ) : (∫⁻ w, f n w ∂P) ≤ ENNReal.ofReal m := by
    have he := ofReal_variance (hUL n)
    rw [evariance_eq_lintegral_ofReal,hMEq] at he
    exact he ▸ (ENNReal.ofReal_le_ofReal ((hFS n).trans (hbound n)))
  have hAE : ∀ᵐ w ∂P, liminf (fun n => f n w) atTop = ENNReal.ofReal ((A w - m)^2) := by
    filter_upwards [hA] with w hw
    have hL : Tendsto (fun n => U n w - M n) atTop (𝓝 (A w - m)) := hw.sub hM
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.pow 2)).liminf_eq
  calc
    _ = ∫⁻ w, liminf (fun n => f n w) atTop ∂P := lintegral_congr_ae (hAE.mono (fun _ hw => hw.symm))
    _ ≤ liminf (fun n => ∫⁻ w, f n w ∂P) atTop := lintegral_liminf_le' hf
    _ ≤ _ := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat]
      exact iSup_le (fun n => (iInf_le_of_le n (iInf_le_of_le le_rfl le_rfl)).trans (hF n))

private theorem exponentialMeshMeansTendstoTheirRateV1 (c : ℝ) (hc : 0 ≤ c) :
    let m (n : ℕ) := ((n+1:ℕ):ℝ) * (1 - Real.exp (-c / ((n+1:ℕ):ℝ)))
    Tendsto m atTop (𝓝 c) ∧ ∀ n, m n ≤ c := by
  dsimp only
  let m (n : ℕ) := ((n+1:ℕ):ℝ) * (1 - Real.exp (-c / ((n+1:ℕ):ℝ)))
  have hUp (n : ℕ) : m n ≤ c := by
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    have hExp := Real.add_one_le_exp (-c / N)
    have h : 1 - Real.exp (-c / N) ≤ c / N := by simp only [neg_div] at hExp ⊢; linarith
    calc
      m n = N * (1 - Real.exp (-c / N)) := rfl
      _ ≤ N * (c / N) := mul_le_mul_of_nonneg_left h hN.le
      _ = c := by field_simp
  have hLo (n : ℕ) :
      c / (1 + c / ((n+1:ℕ):ℝ)) ≤ m n := by
    let N : ℝ := ((n+1:ℕ):ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    let x := c/N
    have hx : 0 ≤ x := div_nonneg hc hN.le
    have hExp : Real.exp (-x) ≤ (1+x)⁻¹ := by
      rw [Real.exp_neg]
      apply (inv_le_inv₀ (Real.exp_pos x) (by linarith : 0 < 1+x)).mpr
      linarith [Real.add_one_le_exp x]
    have hRepl : m n = N * (1 - Real.exp (-x)) := by
      dsimp [m,N,x]
      rw [neg_div]
    calc
      _ = N * (1 - (1+x)⁻¹) := by
        change c / (1+x) = N * (1 - (1+x)⁻¹)
        have hpos : 0 < 1+x := by linarith
        field_simp
        dsimp [x]
        field_simp
        ring
      _ ≤ m n := by
        rw [hRepl]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hExp _) hN.le
  have hDiv : Tendsto (fun n : ℕ => c / ((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul c
    convert hh using 2 <;> simp [div_eq_mul_inv]
  have hLim : Tendsto (fun n : ℕ => c / (1 + c / ((n+1:ℕ):ℝ))) atTop (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))).div (tendsto_const_nhds.add hDiv) (by norm_num : (1:ℝ)+0 ≠ 0)
    simpa only [Pi.div_def,add_zero,div_one] using h
  refine ⟨?_, hUp⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLim tendsto_const_nhds hLo hUp

private theorem chronologicalRangeEstimatorDyadicL2V1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (hYm : ∀ t, Measurable (Y t))
    (s q C : ℝ) (hs : 0 < s) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hPath : ∀ᵐ w ∂P, Y 0 w = 0 ∧ Monotone (fun t => Y t w) ∧
      ∀ t ∈ Icc (0:ℝ) s, ContinuousWithinAt (fun r => Y r w) (Ici t) t)
    (hExp : ∀ (n : ℕ) (i : Fin ((2:ℕ)^n)),
      (∫ w, Real.exp (-q * (Y (s*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w -
        Y (s*(i.val:ℝ)/(2:ℝ)^n) w)) ∂P) = Real.exp (-C/(2:ℝ)^n))
    (hIndep : ∀ n, Pairwise (fun i j : Fin ((2:ℕ)^n) =>
      IndepFun (fun w => Y (s*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y (s*(i.val:ℝ)/(2:ℝ)^n) w)
        (fun w => Y (s*((j.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y (s*(j.val:ℝ)/(2:ℝ)^n) w) P)) :
    let A (w : Ω) := ∫ x in 0..Y s w, q * Real.exp (-q *
      (x - sSup (closure ((fun r => Y r w) '' Icc 0 s) ∩ Iio x)))
    AEMeasurable A P ∧ (∫⁻ w, ENNReal.ofReal ((A w - C)^2) ∂P) ≤ ENNReal.ofReal C := by
  dsimp only
  let A (w : Ω) := ∫ x in 0..Y s w, q * Real.exp (-q *
    (x - sSup (closure ((fun r => Y r w) '' Icc 0 s) ∩ Iio x)))
  change AEMeasurable A P ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂P) ≤ ENNReal.ofReal C
  let k (n : ℕ) := (2:ℕ)^n
  let T (n i : ℕ) := s*(i:ℝ)/(2:ℝ)^n
  let Z (n i : ℕ) (w : Ω) := Y (T n (i+1)) w - Y (T n i) w
  let W (n : ℕ) (i : Fin (k n)) (w : Ω) := 1-Real.exp (-q*Z n i w)
  have hZ (n i : ℕ) : Measurable (Z n i) := (hYm _).sub (hYm _)
  have hW (n : ℕ) (i : Fin (k n)) : Measurable (W n i) := by
    exact measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_const.mul (hZ n i)))
  have hTM (n : ℕ) : Monotone (T n) := by
    intro i j hij
    have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hs.le) (by positivity)
  have hB (n : ℕ) (i : Fin (k n)) : ∀ᵐ w ∂P, 0 ≤ W n i w ∧ W n i w ≤ 1 := by
    filter_upwards [hPath] with w hw
    have hz : 0 ≤ Z n i w := sub_nonneg.mpr (hw.2.1 (hTM n (Nat.le_succ i)))
    have he : Real.exp (-q*Z n i w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hz)
    exact ⟨sub_nonneg.mpr he,sub_le_self _ (Real.exp_pos _).le⟩
  have hI (n : ℕ) : Pairwise (fun i j : Fin (k n) => IndepFun (W n i) (W n j) P) := by
    intro i j hij
    have h := hIndep n hij
    have hc : Measurable (fun x : ℝ => 1-Real.exp (-q*x)) := by fun_prop
    exact h.comp hc hc
  have hA : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, W n i w) atTop (𝓝 (A w)) := by
    filter_upwards [hPath] with w hw
    let R (n : ℕ) := (fun i : ℕ => Y (T n i) w) '' Iic (k n)
    obtain ⟨hm,hc⟩ := dyadicSamplesFillClosedRightContinuousRangeV1 (fun t => Y t w) s hs hw.2.2
    have h0 (n : ℕ) : 0 ∈ R n := by
      refine ⟨0,by simp,rfl.trans ?_⟩
      simpa [T] using hw.1
    have hRl (n : ℕ) : R n ⊆ Ici 0 := by
      rintro _ ⟨i,hi,rfl⟩
      change 0 ≤ Y (T n i) w
      rw [← hw.1]
      exact hw.2.1 (by dsimp [T]; positivity)
    have hu : 0 ≤ Y s w := hw.1 ▸ hw.2.1 hs.le
    have hlim := chronologicalRangeEstimatorLimitFromIncreasingRangesV1 R hm h0 hRl (Y s w) q hu hq
    rw [show closure (⋃ n, R n) = closure ((fun t => Y t w) '' Icc 0 s) from hc] at hlim
    apply hlim.congr'
    apply Eventually.of_forall
    intro n
    have hp := finiteChronologicalRangeEstimatorMeshIdentityV1 (fun i => Y (T n i) w)
      (hw.2.1.comp (hTM n)) (k n) q
    have ht0 : Y (T n 0) w = 0 := by simpa [T] using hw.1
    have ht1 : T n (k n) = s := by
      unfold T k
      push_cast
      field_simp
    dsimp only at hp
    rw [ht0,ht1] at hp
    change (∫ x in 0..Y s w, q * Real.exp (-q * (x - sSup (R n ∩ Iio x)))) =
      ∑ i : Fin (k n), W n i w
    rw [hp,← Fin.sum_univ_eq_sum_range]
  have hm (n : ℕ) (i : Fin (k n)) : (∫ w, W n i w ∂P) = 1 - Real.exp (-C/(2:ℝ)^n) := by
    have hEint : Integrable (fun w => Real.exp (-q * Z n i w)) P := by
      refine (integrable_const (1:ℝ)).mono' (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hZ n i))).aestronglyMeasurable ?_
      filter_upwards [hPath] with w hw
      have hz : 0 ≤ Z n i w := sub_nonneg.mpr (hw.2.1 (hTM n (Nat.le_succ i)))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hz
    dsimp only [W]
    rw [integral_sub (integrable_const 1) hEint]
    rw [show (∫ w, Real.exp (-q*Z n i w) ∂P) = Real.exp (-C/(2:ℝ)^n) from hExp n i]
    simp
  have hsM (n : ℕ) : (∑ i : Fin (k n), ∫ w, W n i w ∂P) =
      ((2:ℝ)^n) * (1 - Real.exp (-C/(2:ℝ)^n)) := by
    simp [hm,k,nsmul_eq_mul]
    ring
  have hAux := exponentialMeshMeansTendstoTheirRateV1 C hC
  let d (n : ℕ) := k n - 1
  have hd (n : ℕ) : d n + 1 = k n :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) n))
  have hCast (n : ℕ) : ((d n + 1:ℕ):ℝ) = (2:ℝ)^n := by
    exact_mod_cast (show d n + 1 = (2:ℕ)^n from hd n)
  have hdLim : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hk : Tendsto k atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
    filter_upwards [tendsto_atTop.mp hk (b+1)] with n hn
    have he := hd n
    omega
  have hAm : AEMeasurable A P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (show Measurable (fun w => ∑ i, W n i w) from by fun_prop).aemeasurable) hA
  refine ⟨hAm,?_⟩
  apply independentBoundedMeshLimitSquaredErrorV1 P k W hW hB hI A C hA
  · have ht := hAux.1.comp hdLim
    apply ht.congr'
    apply Eventually.of_forall
    intro n
    change ((d n+1:ℕ):ℝ) * (1-Real.exp (-C/((d n+1:ℕ):ℝ))) =
      ∑ i : Fin (k n), ∫ w, W n i w ∂P
    rw [hCast,hsM]
  · intro n
    have ht := hAux.2 (d n)
    change ((d n+1:ℕ):ℝ) * (1-Real.exp (-C/((d n+1:ℕ):ℝ))) ≤ C at ht
    rw [hCast] at ht
    rw [hsM]
    exact ht

private theorem conditionedSurvivingClockRangeEstimatorL2AEMeasurableV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q))
    (H : NNReal) (hH : 0 < H) (q : ℝ) (hq : 0 ≤ q)
    (hPath : ∀ᵐ w ∂((P (R H))⁻¹ • P.restrict (R H)),
      (Z 0 w).1 = 0 ∧
      Monotone (fun r : NNReal => (Z (min r H) w).1) ∧
      ∀ r : NNReal, ContinuousWithinAt (fun t : NNReal => (Z (min t H) w).1) (Ici r) r) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let Y (t : ℝ) (w : Ω) := ((Z (min t.toNNReal H) w).1:ℝ)
    let A (w : Ω) := ∫ x in 0..Y (H:ℝ) w, q * Real.exp (-q *
      (x - sSup (closure ((fun r => Y r w) '' Icc 0 (H:ℝ)) ∩ Iio x)))
    let C := (H:ℝ) * (φ q-φ 0)
    AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C := by
  dsimp only
  let Q := (P (R H))⁻¹ • P.restrict (R H)
  let Y (t : ℝ) (w : Ω) := ((Z (min t.toNNReal H) w).1:ℝ)
  let A (w : Ω) := ∫ x in 0..Y (H:ℝ) w, q * Real.exp (-q *
    (x - sSup (closure ((fun r => Y r w) '' Icc 0 (H:ℝ)) ∩ Iio x)))
  let C := (H:ℝ)*(φ q-φ 0)
  change AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C
  have hRm (t : NNReal) : MeasurableSet (R t) := hGm t _ (hR t)
  have hZm (t : NNReal) : Measurable (Z t) := (hZ t).mono (hGm t) le_rfl
  have hQ : IsProbabilityMeasure Q :=
    (Kyprianou.Ch06.WorkerC.conditionedKilledIncrementRegeneration
      P G Z R hG hGm hZ hR hAnti hPos hReg H).1
  letI : IsProbabilityMeasure Q := hQ
  have hY (t : ℝ) : Measurable (Y t) := NNReal.continuous_coe.measurable.comp (hZm _).fst
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH
  obtain ⟨hφpos,hCondition⟩ := conditionedSurvivalLaplaceSubtractsKillingRateV1 P Z R hRm φ hφ
  have hC : 0 ≤ C := mul_nonneg H.2 (sub_nonneg.mpr (hφpos q hq))
  have hYp : ∀ᵐ w ∂Q, Y 0 w = 0 ∧ Monotone (fun t => Y t w) ∧
      ∀ t ∈ Icc (0:ℝ) (H:ℝ), ContinuousWithinAt (fun r => Y r w) (Ici t) t := by
    filter_upwards [hPath] with w hw
    refine ⟨by simp [Y,hw.1],fun a b hab => ?_,?_⟩
    · exact_mod_cast hw.2.1 (Real.toNNReal_mono hab)
    · intro t _
      have h1 := (hw.2.2 t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        (fun r hr => Real.toNNReal_mono hr)
      exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt h1
  let N (n : ℕ) := (2:ℕ)^n
  let a (n : ℕ) (i : Fin (N n)) := H * (i.val:NNReal)/(2:NNReal)^n
  let b (n : ℕ) (i : Fin (N n)) := H * ((i.val+1:ℕ):NNReal)/(2:NNReal)^n
  have hM (n : ℕ) (i j : ℕ) (hij : i ≤ j) :
      H * (i:NNReal)/(2:NNReal)^n ≤ H * (j:NNReal)/(2:NNReal)^n := by
    have hi : (i:NNReal) ≤ (j:NNReal) := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi zero_le) zero_le
  have hAb (n : ℕ) (i : Fin (N n)) : a n i ≤ b n i := hM n _ _ (Nat.le_succ _)
  have hBb (n : ℕ) (i : Fin (N n)) : b n i ≤ H := by
    have h := hM n (i.val+1) (N n) (Nat.succ_le_of_lt i.isLt)
    have he : H * (N n : NNReal) / (2:NNReal)^n = H := by
      dsimp [N]
      push_cast
      exact mul_div_cancel_right₀ _ (by positivity)
    rw [he] at h
    exact h
  have hSep (n : ℕ) (i j : Fin (N n)) (hij : i < j) : b n i ≤ a n j :=
    hM n _ _ (Nat.succ_le_of_lt hij)
  have hDelta (n : ℕ) (i : Fin (N n)) : ((b n i-a n i:NNReal):ℝ) = (H:ℝ)/(2:ℝ)^n := by
    rw [NNReal.coe_sub (hAb n i)]
    dsimp [a,b]
    push_cast
    ring
  have hCells (n : ℕ) :=
    (survivingRegenerativeMeshPairwiseIndependentV1
      P G Z R hG hGm hZ hR hAnti hPos hReg H (N n) (a n) (b n) (hAb n) (hBb n) (hSep n)).2
  let J (n : ℕ) (i : Fin (N n)) (w : Ω) := Z (b n i) w - Z (a n i) w
  let D (n : ℕ) (i : Fin (N n)) (w : Ω) :=
    Y ((H:ℝ)*((i.val+1:ℕ):ℝ)/(2:ℝ)^n) w - Y ((H:ℝ)*(i.val:ℝ)/(2:ℝ)^n) w
  have hYD (n : ℕ) (i : Fin (N n)) (w : Ω) :
      D n i w = ((Z (b n i) w).1:ℝ) - ((Z (a n i) w).1:ℝ) := by
    have ha : ((a n i:NNReal):ℝ).toNNReal = a n i := Real.toNNReal_coe
    have hb : ((b n i:NNReal):ℝ).toNNReal = b n i := Real.toNNReal_coe
    dsimp only [D,Y]
    rw [show (H:ℝ)*((i.val+1:ℕ):ℝ)/(2:ℝ)^n = (b n i:ℝ) by
      dsimp [b]; push_cast; rfl,
      show (H:ℝ)*(i.val:ℝ)/(2:ℝ)^n = (a n i:ℝ) by dsimp [a]; push_cast; rfl,
      ha,hb,min_eq_left ((hAb n i).trans (hBb n i)),min_eq_left (hBb n i)]
  have hD (n : ℕ) (i : Fin (N n)) : D n i =ᵐ[Q] (fun w => ((J n i w).1:ℝ)) := by
    filter_upwards [hPath] with w hw
    have hh := hw.2.1 (hAb n i)
    change (Z (min (a n i) H) w).1 ≤ (Z (min (b n i) H) w).1 at hh
    rw [min_eq_left ((hAb n i).trans (hBb n i)),min_eq_left (hBb n i)] at hh
    rw [hYD]
    change _ = (↑((Z (b n i) w).1-(Z (a n i) w).1 : NNReal):ℝ)
    rw [NNReal.coe_sub hh]
  have hJE (n : ℕ) (i : Fin (N n)) :
      (∫ w, Real.exp (-q * ((J n i w).1:ℝ)) ∂Q) = Real.exp (-C/(2:ℝ)^n) := by
    let f (x : NNReal × NNReal) := Real.exp (-q*(x.1:ℝ))
    have hf : AEStronglyMeasurable f (Q.map (J n i)) := (show Measurable f by dsimp [f]; fun_prop).aestronglyMeasurable
    have hJm : Measurable (J n i) := by
      exact (((hZm _).fst).sub (hZm _).fst).prodMk (((hZm _).snd).sub (hZm _).snd)
    change (∫ w, f (J n i w) ∂Q) = _
    rw [← integral_map hJm.aemeasurable hf]
    have hh : Q.map (J n i) = _ := (hCells n).2 i
    rw [hh,integral_map (hZm _).aemeasurable (by dsimp [f]; fun_prop)]
    change (∫ w, Real.exp (-q * ((Z (b n i-a n i) w).1:ℝ)) ∂
      ((P (R (b n i-a n i)))⁻¹ • P.restrict (R (b n i-a n i)))) = _
    rw [hCondition q hq,hDelta]
    unfold C
    congr 1
    ring
  have hDE (n : ℕ) (i : Fin (N n)) :
      (∫ w, Real.exp (-q * D n i w) ∂Q) = Real.exp (-C/(2:ℝ)^n) := by
    rw [← hJE n i]
    apply integral_congr_ae
    filter_upwards [hD n i] with w hw
    rw [hw]
  have hDI (n : ℕ) : Pairwise (fun i j : Fin (N n) => IndepFun (D n i) (D n j) Q) := by
    intro i j hij
    have h := (hCells n).1 hij
    have hf : Measurable (fun x : NNReal × NNReal => (x.1:ℝ)) :=
      NNReal.continuous_coe.measurable.comp measurable_fst
    exact (h.comp hf hf).congr (hD n i).symm (hD n j).symm
  exact chronologicalRangeEstimatorDyadicL2V1 Q Y hY (H:ℝ) q C hHp hq hC hYp hDE hDI

private theorem closedInverseRangeStrictPrefixUnaffectedBySurvivingClampV1
    (T : NNReal → WithTop NNReal) (hT : Monotone T)
    (s a : NNReal) (ha : T s = (a : WithTop NNReal))
    (x : ℝ) (hx : x ≤ (a:ℝ)) :
    let R : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧ T t = (u : WithTop NNReal)}
    let U (r : ℝ) := (((T (min r.toNNReal s)).untopD 0 : NNReal):ℝ)
    closure R ∩ Iio x = closure (U '' Icc 0 (s:ℝ)) ∩ Iio x := by
  dsimp only
  let R : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧ T t = (u : WithTop NNReal)}
  let U (r : ℝ) := (((T (min r.toNNReal s)).untopD 0 : NNReal):ℝ)
  let S := U '' Icc (0:ℝ) (s:ℝ)
  change closure R ∩ Iio x = closure S ∩ Iio x
  have hEq : R ∩ Iio x = S ∩ Iio x := by
    ext y
    constructor
    · rintro ⟨⟨t,u,hy,ht⟩,hxy⟩
      have hta : t ≤ s := by
        by_contra! hh
        have h := hT hh.le
        rw [ha,ht,WithTop.coe_le_coe] at h
        have hu : (a:ℝ) ≤ (u:ℝ) := by exact_mod_cast h
        exact (not_lt_of_ge ((hx.trans hu).trans_eq hy.symm)) hxy
      refine ⟨⟨(t:ℝ),⟨t.2,by exact_mod_cast hta⟩,?_⟩,hxy⟩
      simp [U,hy,ht,min_eq_left hta,WithTop.untopD_coe]
      exact WithTop.untopD_coe 0 u
    · rintro ⟨⟨r,hr,rfl⟩,hx'⟩
      refine ⟨?_,hx'⟩
      let t := min r.toNNReal s
      have h := hT (min_le_right r.toNNReal s)
      rw [ha] at h
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
      refine ⟨t,u,?_,hu.symm⟩
      change (↑((T t).untopD 0 : NNReal):ℝ) = (u:ℝ)
      rw [← hu,WithTop.untopD_coe]
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    have h := (isOpen_Iio.closure_inter (s := R)) ⟨hy,hy'⟩
    rw [hEq] at h
    exact ⟨closure_mono inter_subset_left h,hy'⟩
  · rintro ⟨hy,hy'⟩
    have h := (isOpen_Iio.closure_inter (s := S)) ⟨hy,hy'⟩
    rw [← hEq] at h
    exact ⟨closure_mono inter_subset_left h,hy'⟩

private theorem actualInverseClockEstimatorOnSurvivingHorizonV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (G : NNReal → MeasurableSpace Ω) (Z : NNReal → Ω → NNReal × NNReal)
    (R : NNReal → Set Ω)
    (hG : Monotone G) (hGm : ∀ t, G t ≤ m)
    (hZ : ∀ t, @Measurable Ω (NNReal × NNReal) (G t) inferInstance (Z t))
    (hR : ∀ t, @MeasurableSet Ω (G t) (R t))
    (hAnti : Antitone R) (hPos : ∀ t, P (R t) ≠ 0)
    (hAE : ∀ᵐ w ∂P, ∀ t, Z t w = ((inverseLocalTime L t w).untopD 0,0) ∧
      (w ∈ R t ↔ inverseLocalTime L t w ≠ ⊤))
    (hZ0 : ∀ᵐ w ∂P, Z 0 w = (0,0))
    (hReg : ∀ s t, ∀ D : Set Ω, @MeasurableSet Ω (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ R (s+t) ∩ {w | Z (s+t) w - Z s w ∈ B}) =
          P (D ∩ R s) * P (R t ∩ Z t ⁻¹' B))
    (φ : ℝ → ℝ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ∀ t : NNReal,
      (∫ w in R t, Real.exp (-q * ((Z t w).1:ℝ)) ∂P) = Real.exp (-(t:ℝ) * φ q))
    (H : NNReal) (hH : 0 < H) (q : ℝ) (hq : 0 ≤ q) :
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
      inverseLocalTime L t w = (u : WithTop NNReal)}
    let A (w : Ω) := ∫ x in 0..(↑((inverseLocalTime L H w).untopD 0 : NNReal):ℝ),
      q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
    let C := (H:ℝ)*(φ q-φ 0)
    AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C := by
  dsimp only
  let Q := (P (R H))⁻¹ • P.restrict (R H)
  let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
    inverseLocalTime L t w = (u : WithTop NNReal)}
  let A (w : Ω) := ∫ x in 0..(↑((inverseLocalTime L H w).untopD 0 : NNReal):ℝ),
    q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
  let C := (H:ℝ)*(φ q-φ 0)
  change AEMeasurable A Q ∧ (∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q) ≤ ENNReal.ofReal C
  have hTransfer {p : Ω → Prop} (h : ∀ᵐ w ∂P, p w) : ∀ᵐ w ∂Q, p w :=
    Measure.ae_smul_measure (ae_restrict_of_ae h) _
  have hSurv : ∀ᵐ w ∂Q, w ∈ R H :=
    Measure.ae_smul_measure (ae_restrict_mem (hGm H _ (hR H))) _
  have hPath : ∀ᵐ w ∂Q, (Z 0 w).1 = 0 ∧
      Monotone (fun r : NNReal => (Z (min r H) w).1) ∧
      ∀ r : NNReal, ContinuousWithinAt (fun t : NNReal => (Z (min t H) w).1) (Ici r) r := by
    filter_upwards [hSurv,hTransfer hAE,hTransfer hZ0,hTransfer hX.2.2.2.2] with w hw he hz hp
    have hf := (he H).2.mp hw
    have hCd := Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w H hf hp
    have hE : (fun r : NNReal => (Z (min r H) w).1) =
        (fun r : NNReal => (inverseLocalTime L (min r H) w).untopD 0) := by
      funext r
      rw [(he _).1]
    refine ⟨congrArg Prod.fst hz,?_,?_⟩
    · rw [hE]
      exact hCd.1
    · rw [hE]
      exact fun r => continuous_fst.continuousAt.comp_continuousWithinAt (hCd.2.2 r).1
  obtain ⟨hM,hL2⟩ := conditionedSurvivingClockRangeEstimatorL2AEMeasurableV1
    P G Z R hG hGm hZ hR hAnti hPos hReg φ hφ H hH q hq hPath
  let Y (t : ℝ) (w : Ω) := ((Z (min t.toNNReal H) w).1:ℝ)
  let B (w : Ω) := ∫ x in 0..Y (H:ℝ) w, q * Real.exp (-q *
    (x - sSup (closure ((fun r => Y r w) '' Icc 0 (H:ℝ)) ∩ Iio x)))
  have hEq : B =ᵐ[Q] A := by
    filter_upwards [hSurv,hTransfer hAE] with w hs he
    have hh := (he H).2.mp hs
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp hh
    have hMon := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
    have hY (r : ℝ) : Y r w = (↑((inverseLocalTime L (min r.toNNReal H) w).untopD 0 : NNReal):ℝ) := by
      dsimp only [Y]
      rw [(he _).1]
    have hYY (r : ℝ) := hY r
    have hYR : (fun r => Y r w) =
      (fun r : ℝ => (↑((inverseLocalTime L (min r.toNNReal H) w).untopD 0 : NNReal):ℝ)) := funext hYY
    have hHval : Y (H:ℝ) w = (u:ℝ) := by rw [hY,Real.toNNReal_coe,min_self,← hu,WithTop.untopD_coe]
    dsimp only [B,A]
    rw [hHval,← hu,WithTop.untopD_coe,hYR]
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro x hx
    have hx' : x ∈ Ioc (0:ℝ) (u:ℝ) := (uIoc_of_le u.2) ▸ hx
    have hCut := closedInverseRangeStrictPrefixUnaffectedBySurvivingClampV1
      (fun r => inverseLocalTime L r w) hMon H u hu.symm x hx'.2
    dsimp only at hCut
    rw [← hCut]
  refine ⟨(show AEMeasurable B Q from hM).congr hEq,?_⟩
  have hInt : (∫⁻ w, ENNReal.ofReal ((B w-C)^2) ∂Q) =
      ∫⁻ w, ENNReal.ofReal ((A w-C)^2) ∂Q :=
    lintegral_congr_ae (hEq.mono (fun _ hw => congrArg (fun y => ENNReal.ofReal ((y-C)^2)) hw))
  rw [← hInt]
  exact hL2

private theorem summableSquaredErrorsImplyAlmostSureConvergenceV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ n, AEMeasurable (A n) P)
    (c : ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hBound : ∀ n, (∫⁻ w, ENNReal.ofReal ((A n w-c)^2) ∂P) ≤ C * (2:ℝ≥0∞)⁻¹^n) :
    ∀ᵐ w ∂P, Tendsto (fun n => A n w) atTop (𝓝 c) := by
  let ε (k : ℕ) : ℝ := 1 / ((k+1:ℕ):ℝ)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let S (k n : ℕ) := {w | ε k ≤ dist (A n w) c}
  have hS (k : ℕ) : (∑' n, P (S k n)) ≠ ⊤ := by
    let e : ℝ≥0∞ := ENNReal.ofReal ((ε k)^2)
    have he0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hε k))).ne'
    have heTop : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have hm (n : ℕ) : AEMeasurable (fun w => ENNReal.ofReal ((A n w-c)^2)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable (((hA n).sub_const _).pow_const _)
    have htail (n : ℕ) : P (S k n) ≤ (e⁻¹ * C) * (2:ℝ≥0∞)⁻¹^n := by
      have hsub : S k n ⊆ {w | e ≤ ENNReal.ofReal ((A n w-c)^2)} := by
        intro w hw
        change ε k ≤ dist (A n w) c at hw
        rw [Real.dist_eq] at hw
        have ht : (ε k)^2 ≤ |A n w-c|^2 :=
          (sq_le_sq₀ (hε k).le (abs_nonneg _)).mpr hw
        rw [sq_abs] at ht
        exact ENNReal.ofReal_le_ofReal ht
      have hmarkov := mul_meas_ge_le_lintegral₀ (hm n) e
      have hle : e * P (S k n) ≤ e * P {w | e ≤ ENNReal.ofReal ((A n w-c)^2)} := by
        gcongr
      have hmul : e * P (S k n) ≤ C * (2:ℝ≥0∞)⁻¹^n := hle.trans (hmarkov.trans (hBound n))
      have hmul' : e⁻¹ * (e * P (S k n)) ≤ e⁻¹ * (C * (2:ℝ≥0∞)⁻¹^n) := by
        gcongr
      rw [← mul_assoc,ENNReal.inv_mul_cancel he0 heTop,one_mul,← mul_assoc] at hmul'
      exact hmul'
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htail)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr he0) hC) ENNReal.ofNat_ne_top
  have hp : ∀ᵐ w ∂P, ∀ k : ℕ, ∀ᶠ n in atTop, w ∉ S k n :=
    ae_all_iff.mpr (fun k => ae_eventually_notMem (hS k))
  filter_upwards [hp] with w hw
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  have hεk : ε k < δ := by simpa [ε] using hk
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw k)
  refine ⟨N,fun n hn => ?_⟩
  have hh : dist (A n w) c < ε k := lt_of_not_ge (hN n hn)
  exact hh.trans hεk

private theorem unnormalizedRangeEstimatorVarianceImpliesAlmostSureClockRecoveryV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → ℝ) (hA : ∀ n, AEMeasurable (A n) P)
    (s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℝ)
    (ha : ∀ n, (2:ℝ)^n ≤ a n)
    (hBound : ∀ n, (∫⁻ w, ENNReal.ofReal ((A n w-s*a n)^2) ∂P) ≤ ENNReal.ofReal (s*a n)) :
    ∀ᵐ w ∂P, Tendsto (fun n => A n w/a n) atTop (𝓝 s) := by
  have haPos (n : ℕ) : 0 < a n := (pow_pos (by norm_num : (0:ℝ)<2) _).trans_le (ha n)
  apply summableSquaredErrorsImplyAlmostSureConvergenceV1 P (fun n w => A n w/a n)
    (fun n => (hA n).div_const _) s (ENNReal.ofReal s) ENNReal.ofReal_ne_top
  intro n
  have ha' := haPos n
  have he (w : Ω) : ENNReal.ofReal ((A n w / a n - s)^2) =
      ENNReal.ofReal ((a n)⁻¹^2) * ENNReal.ofReal ((A n w-s*a n)^2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    field_simp
    try ring
  calc
    _ = ENNReal.ofReal ((a n)⁻¹^2) *
        ∫⁻ w, ENNReal.ofReal ((A n w-s*a n)^2) ∂P := by
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((a n)⁻¹^2) * ENNReal.ofReal (s*a n) := by
      gcongr
      exact hBound n
    _ = ENNReal.ofReal (s/a n) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    _ ≤ _ := by
      have hb : 0 < (2:ℝ)^n := pow_pos (by norm_num) _
      have hc : s/a n ≤ s/(2:ℝ)^n := div_le_div_of_nonneg_left hs hb (ha n)
      apply (ENNReal.ofReal_le_ofReal hc).trans
      rw [div_eq_mul_inv,ENNReal.ofReal_mul hs,← inv_pow,ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2:ℝ))]
      try norm_num

private theorem denseLadderLevelsRecoverClockFromMonotoneEstimatorsV1
    (L : NNReal → NNReal) (T : NNReal → WithTop NNReal)
    (hT : Monotone T) (D : Set NNReal) (hD : Dense D)
    (f : ℕ → NNReal → ℝ) (hMon : ∀ n, Monotone (f n))
    (hNonneg : ∀ n t, 0 ≤ f n t)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hLim : ∀ r ∈ D, ∀ u : NNReal, T r = (u : WithTop NNReal) →
      Tendsto (fun n => f n u/a n) atTop (𝓝 (r:ℝ)))
    (t : NNReal)
    (hLower : ∀ r, r < L t → T r ≤ (t : WithTop NNReal))
    (hUpper : ∀ r, L t < r → (t : WithTop NNReal) ≤ T r)
    (hSurvival : ∃ b : NNReal, L t < b ∧ T b ≠ ⊤) :
    Tendsto (fun n => f n t/a n) atTop (𝓝 (L t : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    by_cases hd0 : d < 0
    · exact Eventually.of_forall (fun n => hd0.trans_le (div_nonneg (hNonneg n t) (ha n).le))
    · have hR : d.toNNReal < L t := by
        rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ (le_of_not_gt hd0)]
        exact hd
      obtain ⟨r,hrD,hr⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hR)
      have hRt := hLower r hr.2
      obtain ⟨u,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hRt)
      have hut : u ≤ t := WithTop.coe_le_coe.mp (he ▸ hRt)
      have hdr : d < (r:ℝ) := by
        have h' : (↑d.toNNReal : ℝ) < (r:ℝ) := NNReal.coe_lt_coe.mpr hr.1
        rwa [Real.coe_toNNReal _ (le_of_not_gt hd0)] at h'
      have hF := (tendsto_order.mp (hLim r hrD u he.symm)).1 d hdr
      exact hF.mono (fun n hn => hn.trans_le (div_le_div_of_nonneg_right (hMon n hut) (ha n).le))
  · intro d hd
    obtain ⟨b,hb,hFin⟩ := hSurvival
    have hdpos : 0 ≤ d := (L t).2.trans hd.le
    have hdL : L t < d.toNNReal := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hdpos]
      exact hd
    have hm : L t < min b d.toNNReal := lt_min hb hdL
    obtain ⟨r,hrD,hr⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hm)
    have htr : (t : WithTop NNReal) ≤ T r := hUpper r hr.1
    have hRb : r ≤ b := hr.2.le.trans (min_le_left _ _)
    obtain ⟨u,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top hFin (hT hRb))
    have hut : t ≤ u := WithTop.coe_le_coe.mp (he ▸ htr)
    have hrd : (r:ℝ) < d := by
      have hh := NNReal.coe_lt_coe.mpr (hr.2.trans_le (min_le_right b d.toNNReal))
      rwa [Real.coe_toNNReal _ hdpos] at hh
    have hF := (tendsto_order.mp (hLim r hrD u he.symm)).2 d hrd
    exact hF.mono (fun n hn => (div_le_div_of_nonneg_right (hMon n hut) (ha n).le).trans_lt hn)

private theorem strictPrefixSupOfIncreasingDenseRangeApproximationForEstimator
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => sSup (R n ∩ Iio x)) atTop
      (𝓝 (sSup (closure (⋃ n, R n) ∩ Iio x))) := by
  let S := closure (⋃ n, R n)
  let g (n : ℕ) := sSup (R n ∩ Iio x)
  let G := sSup (S ∩ Iio x)
  have hSbd : BddAbove (S ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRbd (n : ℕ) : BddAbove (R n ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRne (n : ℕ) : (R n ∩ Iio x).Nonempty := ⟨0,h0 n,hx⟩
  have hSne : (S ∩ Iio x).Nonempty := ⟨0,subset_closure (mem_iUnion.mpr ⟨0,h0 0⟩),hx⟩
  have hSub (n : ℕ) : R n ∩ Iio x ⊆ S ∩ Iio x := fun y hy =>
    ⟨subset_closure (mem_iUnion.mpr ⟨n,hy.1⟩),hy.2⟩
  have hg (n m : ℕ) (hnm : n ≤ m) : g n ≤ g m :=
    csSup_le_csSup (hRbd m) (hRne n) (fun _ hy => ⟨hR hnm hy.1,hy.2⟩)
  have hgG (n : ℕ) : g n ≤ G := csSup_le_csSup hSbd (hRne n) (hSub n)
  change Tendsto g atTop (𝓝 G)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hay⟩ := exists_lt_of_lt_csSup hSne ha
    have hyO : y ∈ Ioo a x := ⟨hay,hy.2⟩
    have hyN : Ioo a x ∈ 𝓝 y := isOpen_Ioo.mem_nhds hyO
    have hyC : y ∈ closure (⋃ n, R n) := hy.1
    obtain ⟨z,hzO,hzR⟩ := mem_closure_iff_nhds.mp hyC (Ioo a x) hyN
    obtain ⟨n,hn⟩ := mem_iUnion.mp hzR
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hzO.1.trans_le ((le_csSup (hRbd n) ⟨hn,hzO.2⟩).trans (hg n m hm))
  · intro a ha
    exact Eventually.of_forall (fun n => (hgG n).trans_lt ha)

private theorem strictPrefixSupMonotonePositiveRangeForEstimator
    (R : Set ℝ) (h0 : 0 ∈ R) (hR : R ⊆ Ici 0) :
    Monotone (fun x : ℝ => sSup (R ∩ Iio x)) := by
  intro x y hxy
  change sSup (R ∩ Iio x) ≤ sSup (R ∩ Iio y)
  have hSame (z : ℝ) (hz : z ≤ 0) : R ∩ Iio z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (not_lt_of_ge (hz.trans (hR hv.1))) hv.2
  have hBdd (z : ℝ) : BddAbove (R ∩ Iio z) := ⟨z,fun _ hv => hv.2.le⟩
  by_cases hx : 0 < x
  · exact csSup_le_csSup (hBdd y) ⟨0,h0,hx⟩ (fun _ hz => ⟨hz.1,hz.2.trans_le hxy⟩)
  · rw [hSame x (le_of_not_gt hx),Real.sSup_empty]
    by_cases hy : 0 < y
    · exact le_csSup (hBdd y) ⟨h0,hy⟩
    · rw [hSame y (le_of_not_gt hy),Real.sSup_empty]

private theorem chronologicalRangeEstimatorMonotoneNonnegativeV1
    (R : Set ℝ) (h0 : 0 ∈ R) (hR : R ⊆ Ici 0)
    (q : ℝ) (hq : 0 ≤ q) :
    let A (t : NNReal) := ∫ x in 0..(t:ℝ), q*Real.exp (-q*(x-sSup (R ∩ Iio x)))
    Monotone A ∧ ∀ t, 0 ≤ A t := by
  dsimp only
  let f (x : ℝ) := q*Real.exp (-q*(x-sSup (R∩Iio x)))
  let A (t : NNReal) := ∫ x in 0..(t:ℝ), f x
  change Monotone A ∧ ∀ t, 0 ≤ A t
  have hm := (strictPrefixSupMonotonePositiveRangeForEstimator R h0 hR).measurable
  have hf : Measurable f :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.sub hm)))
  have hpos (x : ℝ) : 0 ≤ f x := mul_nonneg hq (Real.exp_pos _).le
  have hBound (x : ℝ) (hx : 0 ≤ x) : ‖f x‖ ≤ q := by
    rw [Real.norm_of_nonneg (hpos x)]
    have hxx : sSup (R∩Iio x) ≤ x := by
      by_cases hx' : 0 < x
      · exact csSup_le ⟨0,h0,hx'⟩ (fun _ h => h.2.le)
      · have he : x = 0 := le_antisymm (le_of_not_gt hx') hx
        have hset : R∩Iio x = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          have hy0 : 0 ≤ y := hR hy.1
          have hyN : y < 0 := he ▸ hy.2
          exact (not_lt_of_ge hy0) hyN
        rw [hset,Real.sSup_empty,he]
    exact mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr hxx)))
  have hInt (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : IntervalIntegrable f volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hConst : IntegrableOn (fun _ : ℝ => q) (Ioc s t) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hConst.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hBound x (hs.trans hx.1.le)
  refine ⟨?_,fun t => intervalIntegral.integral_nonneg t.2 (fun x _ => hpos x)⟩
  intro s t hst
  have hst' : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast hst
  have hAdd : A s + (∫ x in (s:ℝ)..(t:ℝ), f x) = A t :=
    intervalIntegral.integral_add_adjacent_intervals (hInt 0 s le_rfl s.2) (hInt s t s.2 hst')
  have hp := intervalIntegral.integral_nonneg (μ := volume) (f := f) hst' (fun x _ => hpos x)
  rw [← hAdd]
  exact le_add_of_nonneg_right hp

private theorem continuousAdmissibleClockRecoveredByItsClosedRangeV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
      inverseLocalTime L t w = (u : WithTop NNReal)}
    let A (q : ℝ) (w : Ω) (t : NNReal) := ∫ x in 0..(t:ℝ),
      q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
    ∃ φ : ℝ → ℝ, Tendsto φ atTop atTop ∧
      (∀ᵐ w ∂P, inverseLocalTime L 0 w = (↑(0:NNReal) : WithTop NNReal)) ∧
      ∀ q : ℕ → ℝ, (∀ n, 0 ≤ q n) → (∀ n, (2:ℝ)^n ≤ φ (q n)-φ 0) →
      ∀ᵐ w ∂P, ∀ t : NNReal, (∃ u, L t w < L u w) →
        Tendsto (fun n => A (q n) w t / (φ (q n)-φ 0)) atTop (𝓝 (L t w:ℝ)) := by
  dsimp only
  let S (w : Ω) : Set ℝ := {r | ∃ (t u : NNReal), r = (u:ℝ) ∧
    inverseLocalTime L t w = (u : WithTop NNReal)}
  let A (q : ℝ) (w : Ω) (t : NNReal) := ∫ x in 0..(t:ℝ),
    q * Real.exp (-q*(x-sSup (closure (S w) ∩ Iio x)))
  obtain ⟨G,Z,R,φ,hG,hGm,hZ,hR,hAnti,hAE,hReg,hPos,hPhi,hLim⟩ :=
    continuousAdmissibleClockScalarRateKitV1 P F X L hX hL hCont
  have hSup := hL.2.2.2.1.mono (fun _ h => h.2)
  have hInitial := continuousInverseLadderIsInitiallyContinuousV1 P X L hX hSup
  dsimp only at hInitial
  have ht0 : ∀ᵐ w ∂P, inverseLocalTime L 0 w = (↑(0:NNReal) : WithTop NNReal) := by
    filter_upwards [hInitial] with w hw
    have ht := hw.2.1
    change inverseLocalTime L (0:ℝ).toNNReal w ≠ ⊤ at ht
    rw [Real.toNNReal_zero] at ht
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ht
    have he := congrArg Prod.fst hw.1
    change (inverseLocalTime L (0:ℝ).toNNReal w).untopD 0 = 0 at he
    rw [Real.toNNReal_zero,← hv,WithTop.untopD_coe] at he
    rw [← hv,he]
  have hZ0 : ∀ᵐ w ∂P, Z 0 w = (0,0) := by
    filter_upwards [hAE,ht0] with w hw he
    simpa [he,WithTop.untopD_coe] using (hw 0).1
  refine ⟨φ,hLim,ht0,?_⟩
  intro q hq hRate
  let a (n : ℕ) := φ (q n)-φ 0
  have ha (n : ℕ) : 0 < a n := (pow_pos (by norm_num : (0:ℝ)<2) _).trans_le (hRate n)
  have hRpos (H : NNReal) (hHp : 0 < H) :
      ∀ᵐ w ∂P, w ∈ R H →
        Tendsto (fun n => A (q n) w ((inverseLocalTime L H w).untopD 0) / a n)
          atTop (𝓝 (H:ℝ)) := by
    let Q := (P (R H))⁻¹ • P.restrict (R H)
    let B (n : ℕ) (w : Ω) := A (q n) w ((inverseLocalTime L H w).untopD 0)
    have hB (n : ℕ) : AEMeasurable (B n) Q ∧
        (∫⁻ w, ENNReal.ofReal ((B n w-(H:ℝ)*a n)^2) ∂Q) ≤ ENNReal.ofReal ((H:ℝ)*a n) :=
      actualInverseClockEstimatorOnSurvivingHorizonV1 P X L hX G Z R hG hGm hZ hR
        hAnti hPos hAE hZ0 hReg φ hPhi H hHp (q n) (hq n)
    have hQ := unnormalizedRangeEstimatorVarianceImpliesAlmostSureClockRecoveryV1
      Q B (fun n => (hB n).1) (H:ℝ) H.2 a hRate (fun n => (hB n).2)
    have he : (P (R H))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    have hA : ∀ᵐ w ∂P.restrict (R H),
        Tendsto (fun n => B n w/a n) atTop (𝓝 (H:ℝ)) := by
      apply ae_iff.mpr
      have hh := ae_iff.mp hQ
      change ((P (R H))⁻¹ • P.restrict (R H))
        {w | ¬ Tendsto (fun n => B n w/a n) atTop (𝓝 (H:ℝ))} = 0 at hh
      rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hh
      exact hh.resolve_left he
    exact (ae_restrict_iff' (hGm H _ (hR H))).mp hA
  obtain ⟨D,hDc,hD⟩ := TopologicalSpace.exists_countable_dense NNReal
  letI : Countable D := hDc.to_subtype
  have hDense : ∀ᵐ w ∂P, ∀ H : D,
      inverseLocalTime L H w ≠ ⊤ →
      Tendsto (fun n => A (q n) w ((inverseLocalTime L H w).untopD 0) / a n)
        atTop (𝓝 ((H:NNReal):ℝ)) := by
    apply ae_all_iff.mpr
    intro H
    by_cases hHp : 0 < (H:NNReal)
    · filter_upwards [hRpos H hHp,hAE] with w hw he hf
      exact hw ((he H).2.mpr hf)
    · have he0 : (H:NNReal) = 0 := le_antisymm (le_of_not_gt hHp) bot_le
      filter_upwards [ht0] with w hw _
      simpa [he0,hw,A,WithTop.untopD_coe] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  filter_upwards [hL.2.2.2.1,hDense,ht0] with w hw hDlim ht0w
  intro t hProgress
  have hS0 : 0 ∈ closure (S w) := subset_closure ⟨0,0,by simp,ht0w⟩
  have hSpos : closure (S w) ⊆ Ici 0 :=
    closure_minimal (by rintro _ ⟨_,u,rfl,_⟩; exact u.2) isClosed_Ici
  have hMono (n : ℕ) : Monotone (A (q n) w) :=
    (chronologicalRangeEstimatorMonotoneNonnegativeV1 (closure (S w)) hS0 hSpos (q n) (hq n)).1
  have hNon (n : ℕ) (t : NNReal) : 0 ≤ A (q n) w t :=
    (chronologicalRangeEstimatorMonotoneNonnegativeV1 (closure (S w)) hS0 hSpos (q n) (hq n)).2 t
  let T (r : NNReal) := inverseLocalTime L r w
  have hT : Monotone T := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1
  have hUpper (r : NNReal) (hr : L t w < r) : (t : WithTop NNReal) ≤ T r := by
    apply le_sInf
    rintro _ ⟨u,hu,rfl⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! hlt
    exact (not_lt_of_ge ((hw.2.1 hlt.le).trans hr.le)) hu
  have hLower (r : NNReal) (hr : r < L t w) : T r ≤ (t : WithTop NNReal) := sInf_le ⟨t,hr,rfl⟩
  have hSurv : ∃ b : NNReal, L t w < b ∧ T b ≠ ⊤ := by
    obtain ⟨u,hu⟩ := hProgress
    obtain ⟨b,hb,hbu⟩ := exists_between hu
    exact ⟨b,hb,ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le ⟨u,hbu,rfl⟩)⟩
  apply denseLadderLevelsRecoverClockFromMonotoneEstimatorsV1 (fun t => L t w) T hT D hD
    (fun n => A (q n) w) hMono hNon a ha _ t hLower hUpper hSurv
  intro r hr u hu
  have hfin : inverseLocalTime L r w ≠ ⊤ := hu.trans_ne WithTop.coe_ne_top
  have hh := hDlim ⟨r,hr⟩ hfin
  have he : (inverseLocalTime L r w).untopD 0 = u := by
    change inverseLocalTime L r w = _ at hu
    rw [hu,WithTop.untopD_coe]
  change Tendsto (fun n => A (q n) w ((inverseLocalTime L r w).untopD 0) / a n)
    atTop (𝓝 (r:ℝ)) at hh
  rw [he] at hh
  exact hh

private theorem clockCanIncreaseIffSupportAbove
    (f : StieltjesFunction NNReal) (t : NNReal) :
    (∃ u : NNReal, f t < f u) ↔ ∃ u : NNReal, t < u ∧ u ∈ f.measure.support := by
  constructor
  · rintro ⟨u,hu⟩
    have hP : 0 < f.measure (Ioc t u) := by
      rw [f.measure_Ioc,ENNReal.ofReal_pos]
      exact sub_pos.mpr hu
    by_contra! hn
    have hs : Ioc t u ⊆ f.measure.supportᶜ := fun _ hx => hn _ hx.1
    have he := measure_mono (μ := f.measure) hs
    rw [Measure.measure_compl_support] at he
    exact (not_le_of_gt hP) he
  · rintro ⟨u,htu,hu⟩
    have hu1 : u < u+1 := lt_add_of_pos_right _ zero_lt_one
    have hP := (Measure.mem_support_iff_forall u).mp hu (Ioc t (u+1)) (Ioc_mem_nhds htu hu1)
    rw [f.measure_Ioc,ENNReal.ofReal_pos] at hP
    exact ⟨u+1,sub_pos.mp hP⟩

private theorem continuousClockScaleExtendsAcrossTerminalPlateauV1
    (f g : StieltjesFunction NNReal)
    (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hSupp : f.measure.support = g.measure.support)
    (c : ℝ) (hc : 0 < c)
    (hEq : ∀ t : NNReal, (∃ u : NNReal, f t < f u) → g t = c * f t) :
    ∀ t : NNReal, g t = c * f t := by
  have hm (t : NNReal) : (∃ u : NNReal, f t < f u) ↔ ∃ u : NNReal, g t < g u := by
    rw [clockCanIncreaseIffSupportAbove,clockCanIncreaseIffSupportAbove,hSupp]
  have hF (t : NNReal) : 0 ≤ f t := hf0 ▸ f.mono (show (0:NNReal) ≤ t from bot_le)
  have hG (t : NNReal) : 0 ≤ g t := hg0 ▸ g.mono (show (0:NNReal) ≤ t from bot_le)
  intro t
  apply le_antisymm
  · by_contra! h
    obtain ⟨y,hy,hy'⟩ := exists_between h
    obtain ⟨r,hr,hry⟩ := (intermediate_value_Icc (show (0:NNReal) ≤ t from bot_le)
      hg.continuousOn) ⟨by rw [hg0]; exact (mul_nonneg hc.le (hF t)).trans hy.le,hy'.le⟩
    have he : g r = c * f r := hEq r ((hm r).mpr ⟨t,hry ▸ hy'⟩)
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (f.mono hr.2) hc.le)) (he ▸ hry.symm ▸ hy)
  · by_contra! h
    have hdiv : g t / c < f t := (div_lt_iff₀ hc).mpr (by simpa [mul_comm c] using h)
    obtain ⟨y,hy,hy'⟩ := exists_between hdiv
    obtain ⟨r,hr,hry⟩ := (intermediate_value_Icc (show (0:NNReal) ≤ t from bot_le)
      hf.continuousOn) ⟨by rw [hf0]; exact (div_nonneg (hG t) hc.le).trans hy.le,hy'.le⟩
    have he := hEq r ⟨t,hry ▸ hy'⟩
    have hgt : g t < c*y := by simpa [mul_comm c] using (div_lt_iff₀ hc).mp hy
    exact (not_lt_of_ge (g.mono hr.2)) (by rwa [← hry,← he] at hgt)

private theorem commonApproximantsDetermineDeterministicClockScaleV1
    {A : Type} (C : ℕ → A → ℝ) (a b : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (L M : A → ℝ)
    (hL : ∀ x, Tendsto (fun n => C n x / a n) atTop (𝓝 (L x)))
    (hM : ∀ x, Tendsto (fun n => C n x / b n) atTop (𝓝 (M x)))
    (x₀ : A) (hxL : 0 < L x₀) (hxM : 0 < M x₀) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => a n / b n) atTop (𝓝 c) ∧
      ∀ x, M x = c * L x := by
  let c := M x₀ / L x₀
  have hc : 0 < c := div_pos hxM hxL
  have ht : Tendsto (fun n => a n / b n) atTop (𝓝 c) := by
    have hm := (hM x₀).div (hL x₀) hxL.ne'
    have hev : ∀ᶠ n in atTop, C n x₀ ≠ 0 := by
      filter_upwards [(hL x₀).eventually_ne hxL.ne'] with n hn hz
      exact hn (by rw [hz,zero_div])
    apply hm.congr'
    filter_upwards [hev] with n hn
    change (C n x₀ / b n) / (C n x₀ / a n) = a n / b n
    field_simp [ha n,hb n,hn]
  refine ⟨c,hc,ht,?_⟩
  intro x
  apply tendsto_nhds_unique (hM x)
  apply (ht.mul (hL x)).congr'
  filter_upwards [] with n
  field_simp [ha n,hb n]

private theorem commonClockRangeEstimatorYieldsDeterministicProportionalityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → StieltjesFunction NNReal)
    (E : ℕ → Ω → NNReal → ℝ) (a b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (hGood : ∀ᵐ w ∂P, Continuous (f w) ∧ Continuous (g w) ∧
      f w 0 = 0 ∧ g w 0 = 0 ∧ (f w).measure.support = (g w).measure.support ∧
      (∀ t : NNReal, 0 < t → 0 < f w t ∧ 0 < g w t) ∧
      ∀ t : NNReal, (∃ u, f w t < f w u) →
        Tendsto (fun n => E n w t/a n) atTop (𝓝 (f w t)) ∧
        Tendsto (fun n => E n w t/b n) atTop (𝓝 (g w t))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, g w t = c * f w t := by
  let S : Set Ω := {w | Continuous (f w) ∧ Continuous (g w) ∧
      f w 0 = 0 ∧ g w 0 = 0 ∧ (f w).measure.support = (g w).measure.support ∧
      (∀ t : NNReal, 0 < t → 0 < f w t ∧ 0 < g w t) ∧
      ∀ t : NNReal, (∃ u, f w t < f w u) →
        Tendsto (fun n => E n w t/a n) atTop (𝓝 (f w t)) ∧
        Tendsto (fun n => E n w t/b n) atTop (𝓝 (g w t))}
  have hS : ∀ᵐ w ∂P, w ∈ S := hGood
  let A := {z : S × NNReal // ∃ u, f z.1 z.2 < f z.1 u}
  let L (x : A) := f x.val.1 x.val.2
  let M (x : A) := g x.val.1 x.val.2
  let Y (n : ℕ) (x : A) := E n x.val.1 x.val.2
  have hL (x : A) : Tendsto (fun n => Y n x/a n) atTop (𝓝 (L x)) :=
    (x.val.1.property.2.2.2.2.2.2 x.val.2 x.property).1
  have hM (x : A) : Tendsto (fun n => Y n x/b n) atTop (𝓝 (M x)) :=
    (x.val.1.property.2.2.2.2.2.2 x.val.2 x.property).2
  obtain ⟨w,hw⟩ := hS.exists
  have hf : 0 < f w 1 := (hw.2.2.2.2.2.1 1 zero_lt_one).1
  obtain ⟨t,ht,he⟩ := (intermediate_value_Icc (show (0:NNReal) ≤ 1 from bot_le)
    hw.1.continuousOn) (show f w 1/2 ∈ Icc (f w 0) (f w 1) from by
      rw [hw.2.2.1]; exact ⟨by positivity,by linarith⟩)
  have hft : 0 < f w t := by rw [he]; positivity
  have htp : 0 < t := by
    by_contra! ht0
    have hz : t = 0 := le_antisymm ht0 bot_le
    rw [hz,hw.2.2.1] at hft
    exact (lt_irrefl _ hft)
  let x₀ : A := ⟨(⟨w,hw⟩,t),1,by change f w t < f w 1; rw [he]; linarith⟩
  have hgt : 0 < g w t := (hw.2.2.2.2.2.1 t htp).2
  obtain ⟨c,hc,_,hE⟩ := commonApproximantsDetermineDeterministicClockScaleV1 Y a b ha hb L M
    hL hM x₀ hft hgt
  refine ⟨c,hc,?_⟩
  filter_upwards [hS] with w hw
  apply continuousClockScaleExtendsAcrossTerminalPlateauV1 (f w) (g w) hw.1 hw.2.1
    hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 c hc
  intro t ht
  exact hE ⟨(⟨w,hw⟩,t),ht⟩

private theorem centeredClosedIntervalSubsetBall
    (u δ : NNReal) (ε : ℝ) (hδ : (δ : ℝ) < ε) :
    Icc (u-δ) (u+δ) ⊆ Metric.ball u ε := by
  intro x hx
  change dist x u < ε
  change |(x:ℝ)-(u:ℝ)| < ε
  have hu : (x : ℝ) ≤ (u:ℝ) + (δ:ℝ) := by exact_mod_cast hx.2
  have hl : (u:ℝ) - (δ:ℝ) ≤ (x:ℝ) := by
    by_cases h : δ ≤ u
    · simpa only [NNReal.coe_sub h] using (show (↑(u-δ):ℝ) ≤ ↑x from hx.1)
    · have hh : (u:ℝ) ≤ (δ:ℝ) := by exact_mod_cast (le_of_not_ge h)
      linarith [x.2]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem stieltjesSupportEqualsClosedFiniteInverseRangeV1
    (f : StieltjesFunction NNReal) (T : ℝ → WithTop NNReal)
    (h0 : f 0 = 0)
    (hBefore : ∀ (l : ℝ), 0 ≤ l → ∀ u : NNReal, (u : WithTop NNReal) < T l → f u ≤ l)
    (hAfter : ∀ (l : ℝ), 0 ≤ l → ∀ u : NNReal, T l < (u : WithTop NNReal) → l < f u)
    (hUpper : ∀ (l : ℝ), 0 ≤ l → ∀ u : NNReal, l < f u → T l ≤ (u : WithTop NNReal)) :
    f.measure.support = closure {u : NNReal | ∃ l : ℝ, 0 ≤ l ∧ T l = (u : WithTop NNReal)} := by
  let R := {u : NNReal | ∃ l : ℝ, 0 ≤ l ∧ T l = (u : WithTop NNReal)}
  change f.measure.support = closure R
  have hZero : f.measure ({0} : Set NNReal) = 0 := by
    have hb : IsBot (0 : NNReal) := fun x => (show (0 : NNReal) ≤ x from bot_le)
    rw [← botSet_eq_singleton_of_isBot hb, f.measure_botSet]
  have hGrow (a b : NNReal) (hab : a ≤ b) (h : f a < f b) :
      ∃ u ∈ Icc a b, u ∈ R := by
    have hf0 : 0 ≤ f a := h0 ▸ f.mono ((show (0 : NNReal) ≤ a from bot_le))
    have ht := hUpper (f a) hf0 b h
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) ht)
    have hul : a ≤ u := by
      by_contra! hh
      exact (not_lt_of_ge le_rfl) (hAfter (f a) hf0 a (hu ▸ WithTop.coe_lt_coe.mpr hh))
    refine ⟨u,⟨hul,?_⟩,f a,hf0,hu.symm⟩
    exact WithTop.coe_le_coe.mp (hu.symm ▸ ht)
  apply Subset.antisymm
  · intro u hu
    by_contra hn
    have hU : (closure R)ᶜ ∈ 𝓝 u := isClosed_closure.isOpen_compl.mem_nhds hn
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let δ : NNReal := ⟨ε/2, by positivity⟩
    let a := u-δ
    let b := u+δ
    have hδ : 0 < δ := by change 0 < ε/2; linarith
    have hb : u < b := lt_add_of_pos_right u hδ
    have ha : a ≤ u := tsub_le_self
    have hsub : Icc a b ⊆ (closure R)ᶜ :=
      (centeredClosedIntervalSubsetBall u δ ε (by change ε/2 < ε; linarith)).trans hBall
    have hEq : f b = f a := by
      apply le_antisymm _ (f.mono (ha.trans hb.le))
      by_contra! hh
      obtain ⟨x,hx,hR⟩ := hGrow a b (ha.trans hb.le) hh
      exact hsub hx (subset_closure hR)
    by_cases hp : 0 < u
    · have hau : a < u := tsub_lt_self hp hδ
      have hpos := (Measure.mem_support_iff_forall u).mp hu (Ioc a b) (Ioc_mem_nhds hau hb)
      rw [f.measure_Ioc,hEq,sub_self,ENNReal.ofReal_zero] at hpos
      exact (lt_irrefl (0:ENNReal)) hpos
    · have hu0 : u = 0 := le_antisymm (le_of_not_gt hp) ((show (0 : NNReal) ≤ u from bot_le))
      have ha0 : a = 0 := le_antisymm (ha.trans_eq hu0) ((show (0 : NNReal) ≤ a from bot_le))
      have hpos := (Measure.mem_support_iff_forall u).mp hu (Iic b) (Iic_mem_nhds hb)
      have hset : Iic b = {0} ∪ Ioc a b := by
        ext x
        rw [ha0, mem_union,mem_singleton_iff,mem_Ioc,mem_Iic]
        constructor
        · intro hx
          rcases ((show (0 : NNReal) ≤ x from bot_le)).eq_or_lt with he | ht
          · exact Or.inl he.symm
          · exact Or.inr ⟨ht,hx⟩
        · rintro (rfl | hx)
          · exact (show (0 : NNReal) ≤ b from bot_le)
          · exact hx.2
      rw [hset] at hpos
      have he := measure_union_le ({0}:Set NNReal) (Ioc a b) (μ := f.measure)
      rw [hZero,f.measure_Ioc,hEq,sub_self,ENNReal.ofReal_zero,add_zero] at he
      exact (not_lt_of_ge he) hpos
  · apply closure_minimal _ Measure.isClosed_support
    intro u hu
    obtain ⟨l,hl,hu⟩ := hu
    apply (Measure.mem_support_iff_forall u).mpr
    intro U hU
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
    let δ : NNReal := ⟨ε/2, by positivity⟩
    let a := u-δ
    let b := u+δ
    have hδ : 0 < δ := by change 0 < ε/2; linarith
    have hb : u < b := lt_add_of_pos_right u hδ
    have hLa : f a ≤ l := by
      by_cases hp : 0 < u
      · exact hBefore l hl a (hu.symm ▸ WithTop.coe_lt_coe.mpr (tsub_lt_self hp hδ))
      · have ha0 : a = 0 := le_antisymm (tsub_le_self.trans (le_of_not_gt hp)) ((show (0 : NNReal) ≤ a from bot_le))
        simpa [ha0,h0] using hl
    have hLb : l < f b := hAfter l hl b (hu.symm ▸ WithTop.coe_lt_coe.mpr hb)
    have hpos : 0 < f.measure (Ioc a b) := by
      rw [f.measure_Ioc,ENNReal.ofReal_pos]
      exact sub_pos.mpr (hLa.trans_lt hLb)
    refine hpos.trans_le (measure_mono ?_)
    exact (fun x hx => hBall (centeredClosedIntervalSubsetBall u δ ε
      (by change ε/2 < ε; linarith) ⟨hx.1.le,hx.2⟩))

private theorem admissibleZeroStartClockFiniteInverseRangeEqContactClosureV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (h0 : L 0 w = 0) (hL : Monotone (fun t => L t w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w) :
    closure {u : NNReal | ∃ l : NNReal, inverseLocalTime L l w = (u : WithTop NNReal)} =
      closure (MaximumContactTimes X w) := by
  obtain ⟨f,hf,hSupp⟩ := hSupp
  have hf0 : f 0 = 0 := by simp [hf,h0]
  simp only [h0,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero] at hSupp
  let T (l : ℝ) := inverseLocalTime L l.toNNReal w
  have hUf (l : ℝ) (hl : 0 ≤ l) (u : NNReal) (h : l < f u) : T l ≤ (u : WithTop NNReal) := by
    have hH : l.toNNReal < L u w := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hl, ← hf]
      exact h
    change inverseLocalTime L l.toNNReal w ≤ (u : WithTop NNReal)
    unfold inverseLocalTime
    exact sInf_le ⟨u,hH,rfl⟩
  have hB (l : ℝ) (hl : 0 ≤ l) (u : NNReal) (h : (u : WithTop NNReal) < T l) : f u ≤ l := by
    exact le_of_not_gt (fun hc => (not_le_of_gt h) (hUf l hl u hc))
  have hA (l : ℝ) (hl : 0 ≤ l) (u : NNReal) (h : T l < (u : WithTop NNReal)) : l < f u := by
    change inverseLocalTime L l.toNNReal w < (u : WithTop NNReal) at h
    change sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | l.toNNReal < L v w}) <
      (u : WithTop NNReal) at h
    obtain ⟨y,hy,hvu⟩ := sInf_lt_iff.mp h
    obtain ⟨v,hv,he⟩ := hy
    rw [← he] at hvu
    have hV : v ≤ u := (WithTop.coe_lt_coe.mp hvu).le
    rw [hf, ← Real.coe_toNNReal l hl, NNReal.coe_lt_coe]
    exact hv.trans_le (hL hV)
  have hRange := stieltjesSupportEqualsClosedFiniteInverseRangeV1 f T hf0 hB hA hUf
  rw [← hSupp, hRange]
  congr 1
  ext u
  constructor
  · rintro ⟨l,he⟩
    refine ⟨(l:ℝ),l.2,?_⟩
    simpa [T] using he
  · rintro ⟨l,_,he⟩
    exact ⟨l.toNNReal,he⟩

private theorem positivityFromZeroInverse
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω)
    (hMono : Monotone (fun t => L t w))
    (h0 : inverseLocalTime L 0 w = (↑(0:NNReal) : WithTop NNReal)) :
    ∀ t : NNReal, 0 < t → 0 < L t w := by
  intro t ht
  have h : inverseLocalTime L 0 w < (t : WithTop NNReal) := by rw [h0,WithTop.coe_lt_coe]; exact ht
  change sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | 0 < L v w}) <
    (t : WithTop NNReal) at h
  obtain ⟨y,hy,hyt⟩ := sInf_lt_iff.mp h
  obtain ⟨u,hu,he⟩ := hy
  rw [← he] at hyt
  exact hu.trans_le (hMono (WithTop.coe_lt_coe.mp hyt).le)

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L M : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hM : IsAdmissibleLocalTimeAtMaximum P G X M)
    (hCL : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hCM : ∀ᵐ w ∂P, Continuous (fun t => M t w) ∧ M 0 w = 0) :
    ∃ c : NNReal, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, M t w = c * L t w := by
  classical
  let Range (J : NNReal → Ω → NNReal) (w : Ω) : Set ℝ :=
    {r | ∃ (t u : NNReal), r = (u:ℝ) ∧ inverseLocalTime J t w = (u : WithTop NNReal)}
  let Rfun (J : NNReal → Ω → NNReal) (q : ℝ) (w : Ω) (t : NNReal) :=
    ∫ x in 0..(t:ℝ), q*Real.exp (-q*(x-sSup (closure (Range J w) ∩ Iio x)))
  obtain ⟨φ,hφ,hL0,hLE⟩ := continuousAdmissibleClockRecoveredByItsClosedRangeV1 P F X L hX hL hCL
  obtain ⟨ψ,hψ,hM0,hME⟩ := continuousAdmissibleClockRecoveredByItsClosedRangeV1 P G X M hX hM hCM
  have hq (n : ℕ) : ∃ q : ℝ, 0 ≤ q ∧ (2:ℝ)^n ≤ φ q-φ 0 ∧ (2:ℝ)^n ≤ ψ q-ψ 0 := by
    have he : ∀ᶠ q : ℝ in atTop, 0 ≤ q ∧ (2:ℝ)^n ≤ φ q-φ 0 ∧ (2:ℝ)^n ≤ ψ q-ψ 0 := by
      filter_upwards [eventually_ge_atTop (0:ℝ),
        tendsto_atTop.mp hφ ((2:ℝ)^n+φ 0),tendsto_atTop.mp hψ ((2:ℝ)^n+ψ 0)] with q hq hφq hψq
      exact ⟨hq,le_sub_iff_add_le.mpr hφq,le_sub_iff_add_le.mpr hψq⟩
    exact he.exists
  choose q hqpos hqa hqb using hq
  have hE₁ := hLE q hqpos hqa
  have hE₂ := hME q hqpos hqb
  let D (J : NNReal → Ω → NNReal) (w : Ω) (f : StieltjesFunction NNReal) : Prop :=
    (∀ t, f t = (J t w:ℝ)) ∧
      (f.measure + ENNReal.ofReal (J 0 w:ℝ) • Measure.dirac (0:NNReal)).support =
        closure (MaximumContactTimes X w)
  let chooseF (J : NNReal → Ω → NNReal) (w : Ω) : StieltjesFunction NNReal :=
    if h : ∃ f, D J w f then Classical.choose h
    else ⟨fun _ => 0,monotone_const,fun _ => continuousWithinAt_const⟩
  let f (w : Ω) := chooseF L w
  let g (w : Ω) := chooseF M w
  have hChoice (J : NNReal → Ω → NNReal) (w : Ω) (h : HasLocalTimeSupportAtMaximum X J w) :
      D J w (chooseF J w) := by
    have he : ∃ f, D J w f := h
    unfold chooseF
    rw [dif_pos he]
    exact Classical.choose_spec he
  have hRanges (w : Ω) (J : NNReal → Ω → NNReal) (h0 : J 0 w = 0)
      (hm : Monotone (fun t => J t w)) (hs : HasLocalTimeSupportAtMaximum X J w) :
      closure (Range J w) = (fun u : NNReal => (u:ℝ)) '' closure (MaximumContactTimes X w) := by
    have heq : Range J w = (fun u : NNReal => (u:ℝ)) ''
        {u : NNReal | ∃ l : NNReal, inverseLocalTime J l w = (u : WithTop NNReal)} := by
      ext x
      constructor
      · rintro ⟨t,u,hx,ht⟩
        exact ⟨u,⟨t,ht⟩,hx.symm⟩
      · rintro ⟨u,⟨t,ht⟩,hx⟩
        exact ⟨t,u,hx.symm,ht⟩
    have hEmb : Topology.IsClosedEmbedding (fun u : NNReal => (u:ℝ)) :=
      isClosed_Ici.isClosedEmbedding_subtypeVal
    rw [heq,hEmb.closure_image_eq,
      admissibleZeroStartClockFiniteInverseRangeEqContactClosureV1 X J w h0 hm hs]
  let a (n : ℕ) := φ (q n)-φ 0
  let b (n : ℕ) := ψ (q n)-ψ 0
  have ha (n : ℕ) : a n ≠ 0 := ((pow_pos (by norm_num : (0:ℝ)<2) _).trans_le (hqa n)).ne'
  have hb (n : ℕ) : b n ≠ 0 := ((pow_pos (by norm_num : (0:ℝ)<2) _).trans_le (hqb n)).ne'
  have hGood : ∀ᵐ w ∂P, Continuous (f w) ∧ Continuous (g w) ∧
      f w 0 = 0 ∧ g w 0 = 0 ∧ (f w).measure.support = (g w).measure.support ∧
      (∀ t : NNReal, 0 < t → 0 < f w t ∧ 0 < g w t) ∧
      ∀ t : NNReal, (∃ u, f w t < f w u) →
        Tendsto (fun n => Rfun L (q n) w t/a n) atTop (𝓝 (f w t)) ∧
        Tendsto (fun n => Rfun L (q n) w t/b n) atTop (𝓝 (g w t)) := by
    filter_upwards [hL.2.2.2.1,hM.2.2.2.1,hCL,hCM,hL0,hM0,hE₁,hE₂] with w hl hm hc hd hzl hzm he₁ he₂
    have hf : D L w (f w) := hChoice L w hl.2.2
    have hg : D M w (g w) := hChoice M w hm.2.2
    have hSupEq : (f w).measure.support = (g w).measure.support := by
      have hp := hf.2
      have hq := hg.2
      simp [hc.2] at hp
      simp [hd.2] at hq
      exact hp.trans hq.symm
    have hfF : ((f w):NNReal → ℝ) = fun t => (L t w:ℝ) := funext hf.1
    have hgF : ((g w):NNReal → ℝ) = fun t => (M t w:ℝ) := funext hg.1
    have hfc : Continuous (f w) := by rw [hfF]; exact NNReal.continuous_coe.comp hc.1
    have hgc : Continuous (g w) := by rw [hgF]; exact NNReal.continuous_coe.comp hd.1
    refine ⟨hfc,hgc,by simp [hf.1,hc.2],by simp [hg.1,hd.2],hSupEq,?_,?_⟩
    · intro t ht
      rw [hf.1,hg.1]
      exact ⟨by exact_mod_cast positivityFromZeroInverse L w hl.2.1 hzl t ht,
        by exact_mod_cast positivityFromZeroInverse M w hm.2.1 hzm t ht⟩
    · intro t ht
      have htL : ∃ u, L t w < L u w := by
        obtain ⟨u,hu⟩ := ht
        rw [hf.1,hf.1] at hu
        exact ⟨u,by exact_mod_cast hu⟩
      have htG : ∃ u, g w t < g w u := by
        rw [clockCanIncreaseIffSupportAbove,← hSupEq,← clockCanIncreaseIffSupportAbove]
        exact ht
      have htM : ∃ u, M t w < M u w := by
        obtain ⟨u,hu⟩ := htG
        rw [hg.1,hg.1] at hu
        exact ⟨u,by exact_mod_cast hu⟩
      have hCeq := (hRanges w L hc.2 hl.2.1 hl.2.2).trans
        (hRanges w M hd.2 hm.2.1 hm.2.2).symm
      refine ⟨?_,?_⟩
      · rw [hf.1]
        exact he₁ t htL
      · rw [hg.1]
        have he (n : ℕ) : Rfun L (q n) w t = Rfun M (q n) w t := by
          dsimp only [Rfun]
          rw [hCeq]
        exact (he₂ t htM).congr' (.of_forall (fun n => (congrArg (fun x : ℝ => x/b n) (he n)).symm))
  obtain ⟨c,hc,hcE⟩ := commonClockRangeEstimatorYieldsDeterministicProportionalityV1 P f g
      (fun n => Rfun L (q n)) a b ha hb hGood
  refine ⟨c.toNNReal,by exact_mod_cast (show 0 < (c.toNNReal:ℝ) by simpa [Real.coe_toNNReal _ hc.le] using hc),?_⟩
  filter_upwards [hcE,hL.2.2.2.1,hM.2.2.2.1] with w he hl hm
  intro t
  have hf : D L w (f w) := hChoice L w hl.2.2
  have hg : D M w (g w) := hChoice M w hm.2.2
  have h := he t
  rw [hf.1,hg.1,← Real.coe_toNNReal c hc.le] at h
  exact_mod_cast h
