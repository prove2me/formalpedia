-- Prove2me | solution 1 for unitResolventBoundedByDiscountedEntranceAndTranslatedTestsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:42:09.978163+00:00
-- url     : https://prove2.me/submissions/799b51b3-148e-4008-9fa6-ac2c131d3788

import Mathlib
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (M : Measure ℝ)
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
    (S : Ω → NNReal) (hS : Measurable S) (A : Set Ω) (hA : MeasurableSet A)
    (hLaw : (P.restrict A).map (fun w => (S w,fun u => X (S w+u) w-X (S w) w)) =
      ((P.restrict A).map S).prod (P.map (fun w u => X u w)))
    (B D L : Set ℝ) (hB : MeasurableSet B) (hD : MeasurableSet D) (hL : MeasurableSet L)
    (hShiftLower : ∀ᵐ w ∂P.restrict A, ∀ u,
      X (S w+u) w-X (S w) w ∈ L → X (S w+u) w ∈ B)
    (hShiftUpper : ∀ᵐ w ∂P.restrict A, ∀ u,
      X (S w+u) w ∈ B → X (S w+u) w-X (S w) w ∈ D) :
    let d := ∫⁻ w, ENNReal.ofReal (Real.exp (-((S w:NNReal):ℝ))) ∂P.restrict A
    d * M L ≤ M B ∧
      ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) → M B ≤ d * M D) := by
  have rateOneObservationTimeIsAlmostSurelyPositiveV1 :
      ∀ᵐ t : ℝ ∂expMeasure 1, 0 < t := by
    have hs : {t : ℝ | ¬ 0 < t} = Iio 0 ∪ {0} := by
      apply Set.ext
      intro t
      change (¬ 0 < t) ↔ t < 0 ∨ t = 0
      exact not_lt.trans le_iff_lt_or_eq
    rw [ae_iff,hs]
    have he : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
    apply measure_union_null
    · rw [he,withDensity_apply _ measurableSet_Iio]
      exact lintegral_exponentialPDF_of_nonpos le_rfl
    · rw [he]
      apply withDensity_absolutelyContinuous
      exact measure_singleton 0

  have rateOneResolventAsMeasurablePathOccupationTestV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hm : ∀ t, Measurable (X t))
      (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (M : Measure ℝ)
      (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
        ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1)
      (E : ((NNReal → ℝ) × NNReal) → ℝ) (hE : Measurable E)
      (hEval : ∀ (f : NNReal → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t, E (f,t) = f t) (B : Set ℝ) (hB : MeasurableSet B) :
      M B = ∫⁻ f : NNReal → ℝ, ∫⁻ t : ℝ,
        B.indicator (fun _ => (1:ℝ≥0∞)) (E (f,t.toNNReal)) ∂expMeasure 1
        ∂P.map (fun w t => X t w) := by
    let V := expMeasure 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
    let J (f : NNReal → ℝ) (t : ℝ) :=
      B.indicator (fun _ => (1:ℝ≥0∞)) (E (f,t.toNNReal))
    have hJ : Measurable (Function.uncurry J) :=
      (measurable_const.indicator hB).comp (hE.comp (measurable_fst.prodMk
        (measurable_real_toNNReal.comp measurable_snd)))
    have hv : Measurable (fun f => ∫⁻ t, J f t ∂V) := Measurable.lintegral_prod_right hJ
    let Y := fun w t => X t w
    have hY : Measurable Y := measurable_pi_lambda _ hm
    have hJ' : Measurable (Function.uncurry (fun w : Ω => J (Y w))) :=
      hJ.comp ((hY.comp measurable_fst).prodMk measurable_snd)
    change M B = ∫⁻ f, (∫⁻ t, J f t ∂V) ∂P.map Y
    rw [lintegral_map hv hY,lintegral_lintegral_swap hJ'.aemeasurable,hM B hB]
    apply lintegral_congr
    intro t
    have hh : ∀ᵐ w ∂P, J (Y w) t =
        (X t.toNNReal ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) w := by
      filter_upwards [hr] with w hw
      have h := hEval (Y w) hw t.toNNReal
      by_cases hmem : X t.toNNReal w ∈ B
      · simp [J,h,Y,hmem,indicator_of_mem]
      · simp [J,h,Y,hmem,indicator_of_notMem]
    rw [lintegral_congr_ae hh,lintegral_indicator (hB.preimage (hm _)),
      lintegral_one,Measure.restrict_apply_univ]
    rfl

  have separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1
      {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
      (Q : Measure Ω) [IsFiniteMeasure Q] (W : Measure B) [IsFiniteMeasure W]
      (T : Ω → A) (Z : Ω → B)
      (hT : AEMeasurable T Q) (hZ : AEMeasurable Z Q)
      (hLaw : Q.map (fun w => (T w,Z w)) = (Q.map T).prod W)
      (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ w, f (T w) * g (Z w) ∂Q) = (∫⁻ w, f (T w) ∂Q) * (∫⁻ z, g z ∂W) := by
    let k (p : A × B) := f p.1 * g p.2
    have hk : Measurable k := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      _ = ∫⁻ p, k p ∂Q.map (fun w => (T w,Z w)) :=
        (lintegral_map' hk.aemeasurable (hT.prodMk hZ)).symm
      _ = ∫⁻ p, k p ∂(Q.map T).prod W := by rw [hLaw]
      _ = (∫⁻ t, f t ∂Q.map T) * (∫⁻ z, g z ∂W) :=
        lintegral_prod_mul hf.aemeasurable hg.aemeasurable
      _ = _ := by rw [lintegral_map' hf.aemeasurable hT]

  have exponentialRateOneTailShiftFactorsDiscountV1
      (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ t in Ici a, f (t-a) ∂expMeasure 1) =
        ENNReal.ofReal (Real.exp (-a)) * ∫⁻ u, f u ∂expMeasure 1 := by
    let c := ENNReal.ofReal (Real.exp (-a))
    let p := exponentialPDF 1
    have hp : Measurable p := by
      exact (measurable_exponentialPDFReal 1).ennreal_ofReal
    have he : expMeasure 1 = volume.withDensity p := rfl
    have h' (u : ℝ) : (Ici a).indicator (fun t => p t * f (t-a)) (u+a) = c * (p u * f u) := by
      by_cases hu : 0 ≤ u
      · rw [indicator_of_mem (show u+a ∈ Ici a from mem_Ici.mpr (le_add_of_nonneg_left hu))]
        have hua : 0 ≤ u+a := add_nonneg hu ha
        have heq : -(u+a) = -a + -u := by ring
        have hsub : u+a-a = u := by ring
        simp only [p, exponentialPDF_of_nonneg hu, exponentialPDF_of_nonneg hua, one_mul,
          heq, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg (-a)), hsub, c, mul_assoc]
      · have hu' := lt_of_not_ge hu
        rw [indicator_of_notMem (show u+a ∉ Ici a from not_le.mpr (add_lt_of_neg_left _ hu'))]
        simp [p,exponentialPDF_of_neg hu']
    have hf' : Measurable (fun t : ℝ => f (t-a)) := hf.comp (measurable_id.sub measurable_const)
    rw [he, setLIntegral_withDensity_eq_setLIntegral_mul volume hp
      hf' measurableSet_Ici, lintegral_withDensity_eq_lintegral_mul _ hp hf,
      ← lintegral_indicator measurableSet_Ici]
    change (∫⁻ t, (Ici a).indicator (fun t => p t * f (t-a)) t) =
      c * ∫⁻ u, p u * f u
    have hv := lintegral_add_right_eq_self (μ := volume)
      ((Ici a).indicator (fun t => p t * f (t-a))) a
    rw [← hv]
    simp_rw [h']
    exact lintegral_const_mul'' _ (hp.mul hf).aemeasurable


  classical
  let V := expMeasure 1
  letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
  let Q := P.restrict A
  let Y (w : Ω) (u : NNReal) := X u w
  let Z (w : Ω) (u : NNReal) := X (S w+u) w-X (S w) w
  let k (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
  let d := ∫⁻ w, k (S w) ∂Q
  have hY : Measurable Y := measurable_pi_lambda _ hm
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let J (C : Set ℝ) (f : NNReal → ℝ) (t : ℝ) : ℝ≥0∞ :=
    C.indicator (fun _ => 1) (E (f,t.toNNReal))
  let K (C : Set ℝ) (f : NNReal → ℝ) := ∫⁻ t, J C f t ∂V
  have hJ (C : Set ℝ) (hC : MeasurableSet C) : Measurable (Function.uncurry (J C)) :=
    (measurable_const.indicator hC).comp
      (hE.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)))
  have hK (C : Set ℝ) (hC : MeasurableSet C) : Measurable (K C) :=
    Measurable.lintegral_prod_right (hJ C hC)
  have hk : Measurable k :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable
  have hZeq (w : Ω) (hw : ∀ t, ContinuousWithinAt (Y w) (Ici t) t) :
      ∀ t, ContinuousWithinAt (Z w) (Ici t) t := by
    intro t
    have hmapping : MapsTo (fun u : NNReal => S w + u) (Ici t) (Ici (S w+t)) :=
      by
        intro a ha
        change t ≤ a at ha
        change S w+t ≤ S w+a
        exact add_le_add_right ha _
    exact ((hw (S w+t)).comp ((continuous_const.add continuous_id).continuousWithinAt) hmapping).sub
      continuousWithinAt_const
  have hZ : AEMeasurable Z Q := by
    let W (w : Ω) (u : NNReal) := E (Y w,S w+u) - E (Y w,S w)
    have hW : Measurable W := by
      apply measurable_pi_lambda
      intro u
      exact (hE.comp (hY.prodMk (hS.add measurable_const))).sub (hE.comp (hY.prodMk hS))
    refine hW.aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae hr] with w hw
    funext u
    change E (Y w,S w+u) - E (Y w,S w) = Z w u
    rw [hEval (Y w) hw, hEval (Y w) hw]
  have hR (C : Set ℝ) (hC : MeasurableSet C) : M C = ∫⁻ f, K C f ∂P.map Y :=
    rateOneResolventAsMeasurablePathOccupationTestV1 P X hm hr M hM E hE hEval C hC
  have hR' : M B = ∫⁻ w, K B (Y w) ∂P := by
    rw [hR B hB,lintegral_map (hK B hB) hY]
  have hFactor (C : Set ℝ) (hC : MeasurableSet C) :
      (∫⁻ w, k (S w) * K C (Z w) ∂Q) = d * M C := by
    rw [hR C hC]
    exact separateFiniteTimeAndFutureWeightsFactorOfJointProductLawV1 Q (P.map Y) S Z
      hS.aemeasurable hZ hLaw k (K C) hk (hK C hC)
  have hTail (C : Set ℝ) (hC : MeasurableSet C) (w : Ω) :
      (∫⁻ t in Ici (S w:ℝ), J C (Z w) (t-(S w:ℝ)) ∂V) = k (S w)*K C (Z w) := by
    exact exponentialRateOneTailShiftFactorsDiscountV1 _ (S w).coe_nonneg _ ((hJ C hC).comp
      (measurable_const.prodMk measurable_id))
  have hshift (w : Ω) (t : ℝ) (ht : (S w:ℝ) ≤ t) :
      (t.toNNReal:NNReal) = S w+(t-(S w:ℝ)).toNNReal := by
    have h0 := (S w).coe_nonneg.trans ht
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ h0,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]
    ring
  have hKLower : ∀ᵐ w ∂Q, k (S w)*K L (Z w) ≤ K B (Y w) := by
    filter_upwards [ae_restrict_of_ae hr,hShiftLower] with w hw hlo
    rw [← hTail L hL w]
    refine le_trans (b := ∫⁻ t in Ici (S w:ℝ), J B (Y w) t ∂V) ?_
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    change J L (Z w) (t-(S w:ℝ)) ≤ J B (Y w) t
    have hJ1 := hEval (Z w) (hZeq w hw) (t-(S w:ℝ)).toNNReal
    have hJ2 := hEval (Y w) hw t.toNNReal
    unfold J
    rw [hJ1,hJ2]
    change L.indicator (fun _ => 1) (Z w (t-(S w:ℝ)).toNNReal) ≤
      B.indicator (fun _ => 1) (X t.toNNReal w)
    rw [hshift w t ht]
    by_cases hmem : Z w (t-(S w:ℝ)).toNNReal ∈ L
    · rw [indicator_of_mem hmem,indicator_of_mem (hlo _ hmem)]
    · rw [indicator_of_notMem hmem]
      exact bot_le
  have hKUpper (hNoEarly : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) :
      ∀ᵐ w ∂Q, K B (Y w) ≤ k (S w)*K D (Z w) := by
    filter_upwards [ae_restrict_of_ae hr,ae_restrict_of_ae hNoEarly,hShiftUpper] with w hw hearly hup
    rw [← hTail D hD w,← lintegral_indicator measurableSet_Ici]
    apply lintegral_mono_ae
    filter_upwards [rateOneObservationTimeIsAlmostSurelyPositiveV1] with t ht
    have hJ2 := hEval (Y w) hw t.toNNReal
    change J B (Y w) t ≤ (Ici (S w:ℝ)).indicator (fun t => J D (Z w) (t-(S w:ℝ))) t
    simp only [J,hJ2,Y]
    by_cases hmB : X t.toNNReal w ∈ B
    · have htpos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
      have he2 := (hearly _ htpos hmB).2
      have he3 : (S w:ℝ) ≤ t := by
        have he3' : (S w:ℝ) ≤ (t.toNNReal:ℝ) := by exact_mod_cast he2
        rwa [Real.coe_toNNReal _ ht.le] at he3' 
      rw [indicator_of_mem hmB,indicator_of_mem (show t ∈ Ici (S w:ℝ) from he3)]
      rw [hEval (Z w) (hZeq w hw)]
      have hx := hup (t-(S w:ℝ)).toNNReal (hshift w t he3 ▸ hmB)
      rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hmB]
      exact bot_le
  have hcut (hNoEarly : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) :
      ∫⁻ w, K B (Y w) ∂P = ∫⁻ w, K B (Y w) ∂Q := by
    rw [← lintegral_indicator hA]
    apply lintegral_congr_ae
    filter_upwards [hr,hNoEarly] with w hw hearly
    by_cases hwa : w ∈ A
    · rw [indicator_of_mem hwa]
    · rw [indicator_of_notMem hwa]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [rateOneObservationTimeIsAlmostSurelyPositiveV1] with t ht
      change J B (Y w) t = 0
      rw [show J B (Y w) t = B.indicator (fun _ => 1) (X t.toNNReal w) from by simp [J,hEval (Y w) hw,Y]]
      exact indicator_of_notMem (fun h => hwa ((hearly _ (Real.toNNReal_pos.mpr ht) h).1)) (fun _ => 1)
  change d * M L ≤ M B ∧
    ((∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → X t w ∈ B → w ∈ A ∧ S w ≤ t) → M B ≤ d * M D)
  constructor
  · rw [← hFactor L hL,hR']
    exact (lintegral_mono_ae hKLower).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  · intro hNoEarly
    rw [← hFactor D hD,hR',hcut hNoEarly]
    exact lintegral_mono_ae (hKUpper hNoEarly)
