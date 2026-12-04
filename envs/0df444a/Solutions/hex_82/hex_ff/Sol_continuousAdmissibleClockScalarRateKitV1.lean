-- Prove2me | solution 1 for continuousAdmissibleClockScalarRateKitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:55:00.680015+00:00
-- url     : https://prove2.me/submissions/feb68d49-f15b-4798-ab7b-22947aa4070d

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Theorems.hex_3d.hex_c7.Thm_Kyprianou_Ch06_WorkerC_continuousInverseSequenceRegenerationWithoutCompleteness
import Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
import Theorems.hex_8b.hex_e0.Thm_killedRegenerativeKernelConvolutionV1
import Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.LeftRightLim
open Set Filter MeasureTheory Kyprianou.Ch06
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

theorem solution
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
