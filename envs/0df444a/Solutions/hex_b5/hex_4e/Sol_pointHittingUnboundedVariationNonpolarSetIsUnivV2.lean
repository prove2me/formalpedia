-- Prove2me | solution 1 for pointHittingUnboundedVariationNonpolarSetIsUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:55:22.83716+00:00
-- url     : https://prove2.me/submissions/2d4acece-82ce-446f-862e-e04a6ad46576

import Theorems.hex_18.hex_17.Thm_realSourcePositivePointHittingLocusAdditiveV1
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Mathlib
import Theorems.hex_c9.hex_d6.Thm_realLevyNonAntitoneReachesEveryPositiveLevelV1
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_ae.hex_9b.Thm_nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
import Theorems.hex_da.hex_06.Thm_unitResolventDiscountedPointAndIntervalEntranceBoundsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology Pointwise
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    (0 < sigma2 ∨ ¬ ((∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤)) →
    Integrable (fun θ : ℝ => ((1 : ℂ) / (1 + Psi θ)).re) volume → {x : ℝ | 0 < P {w : Omega | ∃ t : NNReal, 0 < t ∧ X t w = x}} = Set.univ := by
  have unitExponentialObservationCharacteristicLawV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (Psi : ℝ → ℂ)
      (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
      (hPsi : ∀ (t : NNReal) (θ : ℝ),
        (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
          Complex.exp (-((t : ℝ) : ℂ) * Psi θ)) :
      ∃ (M : Measure ℝ) (_ : IsProbabilityMeasure M),
        (∀ θ, charFun M θ = (1 + Psi θ)⁻¹) ∧
        ∀ B : Set ℝ, MeasurableSet B → M B =
          ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1 := by
    let V : Measure ℝ := expMeasure 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_expMeasure (by norm_num)
    let Q : Measure (ℝ × Ω) := V.prod P
    obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let Z (tw : ℝ × Ω) := E ((fun t => X t tw.2), tw.1.toNNReal)
    have hZ : Measurable Z :=
      hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_snd).prodMk
        (measurable_real_toNNReal.comp measurable_fst))
    have hZX : ∀ᵐ w ∂P, ∀ t : ℝ, Z (t,w) = X t.toNNReal w :=
      hX.2.2.2.2.mono (fun w hw t => hEval _ (fun u => (hw u).1) _)
    let M := Q.map Z
    have hM : IsProbabilityMeasure M := Measure.isProbabilityMeasure_map hZ.aemeasurable
    refine ⟨M,hM,?_,?_⟩
    · intro θ
      let f (x : ℝ) := Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)
      have hf : Measurable f := by fun_prop
      have hnorm (x : ℝ) : ‖f x‖ = 1 := by simp [f, Complex.norm_exp, Complex.mul_re,Complex.mul_im]
      have hFi : Integrable (f ∘ Z) Q := by
        apply (integrable_const (μ := Q) (1 : ℝ)).mono' (hf.comp hZ).aestronglyMeasurable
        exact Filter.Eventually.of_forall (fun w => (hnorm (Z w)).le)
      have hP0 : 0 ≤ (Psi θ).re := by
        have hh := congrArg norm (hPsi 1 θ)
        simp only [NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul, Complex.norm_exp,
          Complex.neg_re] at hh
        have he : ‖∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X 1 w : ℂ)) ∂P‖ ≤ 1 := by
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          simp [Complex.norm_exp, Complex.mul_re,Complex.mul_im]
        exact neg_nonpos.mp (Real.exp_le_one_iff.mp (hh ▸ he))
      have hV0 : ∀ᵐ t : ℝ ∂V, 0 ≤ t := by
        rw [ae_iff]
        rw [show {a : ℝ | ¬0 ≤ a} = Iio 0 by ext a; exact not_le]
        unfold V expMeasure gammaMeasure
        rw [withDensity_apply _ measurableSet_Iio]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
        exact exponentialPDF_of_neg ht
      rw [charFun_apply_real]
      change (∫ x, f x ∂Q.map Z) = _
      rw [integral_map hZ.aemeasurable hf.aestronglyMeasurable]
      have hprod : (∫ tw, f (Z tw) ∂Q) = ∫ t, ∫ w, f (Z (t,w)) ∂P ∂V := integral_prod _ hFi
      rw [hprod]
      have heq : (∫ t, ∫ w, f (Z (t,w)) ∂P ∂V) =
          ∫ t, Complex.exp (-(Psi θ) * (t : ℂ)) ∂V := by
        apply integral_congr_ae
        filter_upwards [hV0] with t ht
        have hi : (∫ w, f (Z (t,w)) ∂P) =
            ∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t.toNNReal w : ℂ)) ∂P := by
          apply integral_congr_ae
          filter_upwards [hZX] with w hw
          rw [hw t]
          unfold f
          congr 1
          ring
        rw [hi, hPsi, Real.coe_toNNReal t ht]
        congr 1
        ring
      rw [heq]
      simpa using Kyprianou.Ch06.exponentialClockComplexLaplaceTransform 1 (by norm_num) (Psi θ) hP0
    · intro B hB
      let g (z : ℝ × Ω) : ENNReal := (Z ⁻¹' B).indicator 1 z
      rw [Measure.map_apply hZ hB, ← lintegral_indicator_one (hZ hB)]
      change (∫⁻ z, g z ∂Q) = _
      have hg : Measurable g := measurable_const.indicator (hZ hB)
      rw [show Q = V.prod P from rfl, lintegral_prod _ hg.aemeasurable]
      apply lintegral_congr
      intro t
      change (∫⁻ y, g (t,y) ∂P) = P ((X t.toNNReal) ⁻¹' B)
      rw [← lintegral_indicator_one ((hX.1 t.toNNReal) hB)]
      apply lintegral_congr_ae
      filter_upwards [hZX] with w hw
      by_cases hx : X t.toNNReal w ∈ B
      · have hz : (t,w) ∈ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
        simp only [g,Set.indicator_of_mem hz,Set.indicator_of_mem (show w ∈ X t.toNNReal ⁻¹' B from hx)]
        rfl
      · have hz : (t,w) ∉ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
        simp only [g,Set.indicator_of_notMem hz,Set.indicator_of_notMem (show w ∉ X t.toNNReal ⁻¹' B from hx)]

  have delayedTranslatedOpenSetHasJointVersionV1
      {Ω : Type} [MeasurableSpace Ω] (X : NNReal → Ω → ℝ)
      (hm : ∀ t, Measurable (X t)) (d : NNReal) (O : Set ℝ) (hO : IsOpen O) :
      ∃ E : ℝ × Ω → WithTop NNReal, Measurable E ∧
        ∀ (x : ℝ) (w : Ω),
          (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) →
          E (x,w) = sInf {u : WithTop NNReal | ∃ t : NNReal,
            d ≤ t ∧ X t w - x ∈ O ∧ u = (t : WithTop NNReal)} := by
    classical
    let Q (q : ℚ) (z : ℝ × Ω) : WithTop NNReal :=
      if d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal z.2 - z.1 ∈ O then
        ((q:ℝ).toNNReal : WithTop NNReal) else ⊤
    have hQ (q : ℚ) : Measurable (Q q) := by
      by_cases hq : d ≤ (q:ℝ).toNNReal
      · simp only [Q,hq,true_and]
        have h : MeasurableSet {z : ℝ × Ω | X (q:ℝ).toNNReal z.2 - z.1 ∈ O} := by
          exact hO.measurableSet.preimage (((hm _).comp measurable_snd).sub measurable_fst)
        exact Measurable.ite h measurable_const measurable_const
      · simp only [Q,hq,false_and,if_false]
        exact measurable_const
    refine ⟨fun z => ⨅ q, Q q z,Measurable.iInf hQ,?_⟩
    intro x w hw
    let T : WithTop NNReal := ⨅ q, Q q (x,w)
    change T = sInf _
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨t,ht,htx,rfl⟩
      by_contra! hbad
      have hB : ∃ b : NNReal, t < b ∧ (b : WithTop NNReal) < T := by
        by_cases he : T = ⊤
        · exact ⟨t+1, by simp, by rw [he]; exact WithTop.coe_lt_top _⟩
        · lift T to NNReal using he with z hz
          obtain ⟨b,htb,hbz⟩ := exists_between (WithTop.coe_lt_coe.mp hbad)
          exact ⟨b,htb,WithTop.coe_lt_coe.mpr hbz⟩
      obtain ⟨b,htb,hbT⟩ := hB
      have hGood : ∀ᶠ u in nhdsWithin t (Ici t), X u w - x ∈ O :=
        ((hw t).sub continuousWithinAt_const).tendsto (hO.mem_nhds htx)
      obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hGood
      have htbr : (t : ℝ) < (b : ℝ) := by exact_mod_cast htb
      have hmid : (t : ℝ) < min ((t : ℝ) + δ) (b : ℝ) :=
        lt_min (by linarith) htbr
      obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn hmid
      have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (by positivity) hqt
      let u := Real.toNNReal (q : ℝ)
      have hu : (u : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos.le
      have hut : t < u := by exact_mod_cast (show (t : ℝ) < (u : ℝ) by rw [hu]; exact hqt)
      have hdist : dist u t < δ := by
        rw [NNReal.dist_eq,hu,abs_of_nonneg (sub_nonneg.mpr hqt.le)]
        linarith [min_le_left ((t : ℝ)+δ) (b : ℝ)]
      have hux : X u w - x ∈ O := hBall ⟨hdist,hut.le⟩
      have hub : u < b := by
        exact_mod_cast (show (u : ℝ) < (b : ℝ) by rw [hu]; exact hqb.trans_le (min_le_right _ _))
      have hle : T ≤ (u : WithTop NNReal) := by
        calc
          T ≤ Q q (x,w) := iInf_le _ _
          _ = (u : WithTop NNReal) := by
            change (if d ≤ u ∧ X u w - x ∈ O then (u : WithTop NNReal) else ⊤) = _
            rw [if_pos ⟨ht.trans hut.le,hux⟩]
      exact (not_lt_of_ge hle) ((WithTop.coe_lt_coe.mpr hub).trans hbT)
    · apply le_iInf
      intro q
      by_cases hq : d ≤ (q:ℝ).toNNReal ∧ X (q:ℝ).toNNReal w - x ∈ O
      · simp only [Q,hq,if_true]
        apply sInf_le
        exact ⟨_,hq.1,hq.2,rfl⟩
      · simp only [Q,hq,if_false]
        exact le_top



  have translatedThickeningMembershipV1 (K : Set ℝ) (x z d : ℝ) :
      z ∈ Metric.thickening d {y | y - x ∈ K} ↔ z - x ∈ Metric.thickening d K := by
    rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
    constructor
    · rintro ⟨y,hy,hd⟩
      exact ⟨y-x,hy,by rwa [Real.dist_eq,show z-x-(y-x)=z-y by ring,← Real.dist_eq]⟩
    · rintro ⟨y,hy,hd⟩
      refine ⟨y+x,?_,?_⟩
      · change y+x-x ∈ K
        simpa using hy
      · rwa [Real.dist_eq,show z-(y+x)=z-x-y by ring,← Real.dist_eq]


  have positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
      {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω) (B : Set ℝ) (hB : IsClosed B)
      (hX : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
      (∀ t : NNReal, 0 < t → X t w ∈ B →
        Kyprianou.Ch03.firstHittingTime X B w ≤ (t : WithTop NNReal)) ∧
      (∀ s : NNReal, Kyprianou.Ch03.firstHittingTime X B w = (s:WithTop NNReal) → X s w ∈ B) := by
    let S := {t : NNReal | 0 < t ∧ X t w ∈ B}
    have hS : BddBelow S := ⟨0,fun _ _ => zero_le⟩
    change (∀ t : NNReal, 0 < t → X t w ∈ B →
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' S) ≤ t) ∧ _
    refine ⟨?_,?_⟩
    · intro t ht htB
      exact sInf_le ⟨t,⟨ht,htB⟩,rfl⟩
    · intro t hn
      change sInf ((fun z : NNReal => (z : WithTop NNReal)) '' S) = t at hn
      have hne : S.Nonempty := by
        by_contra! he
        exact WithTop.coe_ne_top (by simpa only [he, image_empty, sInf_empty] using hn.symm)
      rw [← WithTop.coe_sInf' hne hS,WithTop.coe_inj] at hn
      have hcl : t ∈ closure S := hn ▸ csInf_mem_closure hne hS
      have hsub : S ⊆ Ici t := by
        intro u hu
        exact hn ▸ csInf_le hS hu
      have hc := ((hX t).mono hsub).mem_closure hcl (show MapsTo (fun u => X u w) S B from fun u hu => hu.2)
      rwa [hB.closure_eq] at hc


  have universalRawPathPositivePointContactTestV1 :
      ∃ J : ℝ → (NNReal → ℝ) → Prop, MeasurableSet {xf : ℝ × (NNReal → ℝ) | J xf.1 xf.2} ∧
        (∀ (x : ℝ) (f : NNReal → ℝ),
          (∀ t, ContinuousWithinAt f (Ici t) t) → J x f → ∃ t : NNReal, 0 < t ∧ f t = x) ∧
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
          (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
          (X : NNReal → Ω → ℝ)
          (hX : IsLevyProcess X P)
          (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
          (h0 : ∀ᵐ w ∂P, X 0 w = 0)
          (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
          (x : ℝ), x ≠ 0 →
            ∀ᵐ w ∂P, J x (fun u => X u w) ↔ ∃ t : NNReal, 0 < t ∧ X t w = x := by
    let A := NNReal → ℝ
    let U (t : NNReal) (f : A) := f t
    have hU : ∀ t, Measurable (U t) := fun t => measurable_pi_apply t
    have hJE := fun m n : ℕ => delayedTranslatedOpenSetHasJointVersionV1 U hU
      (1/((m:NNReal)+1)) (Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ)) Metric.isOpen_thickening
    choose E hE hE' using hJE
    let T (xf : ℝ × A) : WithTop NNReal := ⨅ m, ⨆ n, E m n xf
    have hT : Measurable T := Measurable.iInf (fun m => Measurable.iSup (hE m))
    let S (xf : ℝ × A) : NNReal := (T xf).untopD 0
    have hS : Measurable S := hT.untopD _
    obtain ⟨V,hV,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
    let J (x : ℝ) (f : A) := 0 < S (x,f) ∧ V (f,S (x,f)) = x
    have hJ : MeasurableSet {xf : ℝ × A | J xf.1 xf.2} := by
      have hJ' : {xf : ℝ × A | J xf.1 xf.2} =
          {xf | 0 < S xf} ∩ {xf | V (xf.2,S xf) = xf.1} := by
        ext p
        cases p
        rfl
      rw [hJ']
      exact (measurableSet_lt measurable_const hS).inter
        (measurableSet_eq_fun (hV.comp (measurable_snd.prodMk hS)) measurable_fst)
    refine ⟨J,hJ,?_,?_⟩
    · intro x f hf h
      exact ⟨S (x,f),h.1,(hEval f hf _).symm.trans h.2⟩
    · intro Ω inst P instP instQ F X hX hF hFC h0 hr x hx
      have ha := Kyprianou.Ch03.closedHitDelayedApproxAEEqV1 P F X hX hF {x}
        isClosed_singleton (fun j n => Kyprianou.Ch03.delayedOpenHitStoppingV1 P F X hX hF hFC
          (1 / ((j:NNReal)+1)) _ Metric.isOpen_thickening)
      filter_upwards [hr,ha,h0] with w hw htime hz
      have heT : T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by
        rw [htime]
        unfold T
        congr with j
        congr with n
        rw [hE' j n x (fun u => X u w) hw]
        congr 1
        apply Set.ext
        intro s
        have he (z : ℝ) : z-x ∈ Metric.thickening (1/((n:ℝ)+1)) ({0}:Set ℝ) ↔
            z ∈ Metric.thickening (1/((n:ℝ)+1)) {x} := by
          rw [← translatedThickeningMembershipV1 _ x z _]
          have he' : {u : ℝ | u-x ∈ ({0}:Set ℝ)} = {x} := by
            apply Set.ext
            intro u
            change u-x = 0 ↔ u = x
            exact sub_eq_zero
          rw [he']
        constructor
        · rintro ⟨t,ht,hz',rfl⟩
          exact ⟨t,⟨ht,(he _).mp hz'⟩,rfl⟩
        · rintro ⟨t,⟨ht,hz'⟩,rfl⟩
          exact ⟨t,ht,(he _).mpr hz',rfl⟩
      constructor
      · intro hj
        exact ⟨S (x,fun u => X u w),hj.1,(hEval _ hw _).symm.trans hj.2⟩
      · rintro ⟨t,ht,hEq⟩
        have hgeo := positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1 X w {x}
          isClosed_singleton hw
        have hfin : Kyprianou.Ch03.firstHittingTime X {x} w ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top (hgeo.1 t ht (mem_singleton_iff.mpr hEq))
        obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hS' : S (x,fun u => X u w) = s := by
          simp only [S,heT,← hs,WithTop.untopD_coe]
        have hsC := mem_singleton_iff.mp (hgeo.2 s hs.symm)
        have hspos : 0 < s := by
          by_contra! h0s
          have he : s = 0 := le_antisymm h0s zero_le
          rw [he,hz] at hsC
          exact hx hsC.symm
        exact ⟨hS'.symm ▸ hspos,by rw [hS',hEval _ hw]; exact hsC⟩

  have realLevyProcessPullsBackAlongMeasurePreservingV1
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

  have realSourcePointHitFromPositiveRayAndNegativeRestartV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (a : ℝ) (ha : 0 ≤ a)
      (hRay : ∀ y : ℝ, a < y → 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = y})
      (s : NNReal) (x : ℝ) (hs : 0 < P {w | X s w < x-a}) :
      0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
    classical
    let Q := P.completion
    let Ωc := NullMeasurableSpace Ω P
    letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
    let pi : Ωc → Ω := fun w => w
    have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
    have hqmap : Measure.map pi Q = P := by
      ext A hA
      rw [Measure.map_apply hpi hA]
      rfl
    let Xc : NNReal → Ωc → ℝ := fun t w => X t w
    have hXc : IsRealLevyProcess Q Xc :=
      realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hqmap⟩ X hX
    let Y (t : NNReal) (w : Ωc) := if t = 0 then 0 else Xc t w
    have hY : IsLevyProcess Y Q := Kyprianou.Ch06.Bridges.realLevySourceToPublished Q Xc hXc
    obtain ⟨F,hF,hRC,_⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation Q Xc hXc
    have he := Kyprianou.Ch06.Bridges.genericZeroNormalisation Q Xc hXc.2.1
    have hr : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t := by
      filter_upwards [hXc.2.2.2.2,he] with w hp hw t
      rw [show (fun u => Y u w) = (fun u => Xc u w) from funext hw]
      exact (hp t).1
    have hzero : ∀ᵐ w ∂Q, Y 0 w = 0 := Eventually.of_forall (by intro w; simp [Y])
    obtain ⟨J,hJ,hGood,hEq⟩ := universalRawPathPositivePointContactTestV1
    let U (w : Ωc) := Xc s w
    let Z (w : Ωc) (t : NNReal) := Xc (s+t) w - Xc s w
    let V (w : Ωc) (t : NNReal) := Xc t w
    have hU : Measurable U := hXc.1 s
    have hV : Measurable V := measurable_pi_lambda _ hXc.1
    have hZ : Measurable Z := measurable_pi_lambda _ (fun t => (hXc.1 _).sub (hXc.1 _))
    have hRaw : Measurable[PerfCorrMSQ.natFiltr Xc s] U :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le s le_rfl le_rfl)
    let μ := Q.map U
    let ν := Q.map V
    have hLaw : Q.map (fun w => (U w,Z w)) = μ.prod ν := by
      apply Measure.ext_prod
      intro B D hB hD
      have he' : (fun w => (U w,Z w)) ⁻¹' B ×ˢ D = Z ⁻¹' D ∩ U ⁻¹' B := by
        ext w
        change (U w ∈ B ∧ Z w ∈ D) ↔ (Z w ∈ D ∧ U w ∈ B)
        exact and_comm
      have h := Kyprianou.Ch06.Bridges.chapterSixRawNaturalRestrictedShiftLawV2 Q Xc hXc s
        (U ⁻¹' B) (hRaw hB)
      change (Q.restrict (U ⁻¹' B)).map Z = Q (U ⁻¹' B) • ν at h
      have h' := congrArg (fun ρ : Measure (NNReal → ℝ) => ρ D) h
      rw [Measure.map_apply hZ hD, Measure.restrict_apply (hZ hD), Measure.smul_apply,smul_eq_mul] at h'
      rw [Measure.map_apply (hU.prodMk hZ) (hB.prod hD),he',h',Measure.prod_prod,
        show μ = Q.map U from rfl,Measure.map_apply hU hB]
    let T : Set (ℝ × (NNReal → ℝ)) := {p | J (x-p.1) p.2}
    have hT : MeasurableSet T := hJ.preimage ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    have hSections (z : ℝ) : MeasurableSet {f | J (x-z) f} :=
      hJ.preimage (measurable_const.prodMk measurable_id)
    have hPz (z : ℝ) (hz : z < x-a) : 0 < ν {f | J (x-z) f} := by
      have htarget : a < x-z := by linarith
      have htar0 : x-z ≠ 0 := (ha.trans_lt htarget).ne'
      have hHit := hRay _ htarget
      have hrEq : V ⁻¹' {f | J (x-z) f} =ᵐ[Q] {w | ∃ t : NNReal, 0 < t ∧ Xc t w = x-z} := by
        filter_upwards [he,hEq Q F Y hY hF hRC hzero hr (x-z) htar0] with w hw hEqv
        apply propext
        change J (x-z) (fun u => Xc u w) ↔ _
        rw [show (fun u => Xc u w) = (fun u => Y u w) from (funext hw).symm,hEqv]
        constructor
        · rintro ⟨t,ht,hHit⟩
          exact ⟨t,ht,(hw t).symm.trans hHit⟩
        · rintro ⟨t,ht,hHit⟩
          exact ⟨t,ht,(hw t).trans hHit⟩
      rw [show ν = Q.map V from rfl, Measure.map_apply hV (hSections z), measure_congr hrEq]
      exact hHit
    have hTm : 0 < μ.prod ν T := by
      rw [Measure.prod_apply hT]
      have hν : Measurable (fun z : ℝ => ν (Prod.mk z ⁻¹' T)) :=
        measurable_measure_prodMk_left hT
      rw [lintegral_pos_iff_support hν]
      have hIncl : Iio (x-a) ⊆ Function.support (fun z : ℝ => ν (Prod.mk z ⁻¹' T)) := by
        intro z hz
        exact (hPz z hz).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hIncl)
      rw [show μ = Q.map U from rfl, Measure.map_apply hU measurableSet_Iio]
      exact hs
    have hGoodPast : ∀ᵐ w ∂Q, (U w,Z w) ∈ T → ∃ t : NNReal, 0 < t ∧ Xc t w = x := by
      filter_upwards [hXc.2.2.2.2] with w hw hc
      have hZr : ∀ t, ContinuousWithinAt (Z w) (Ici t) t := by
        intro t
        have hmap : MapsTo (fun u : NNReal => s+u) (Ici t) (Ici (s+t)) := by
          intro u hu; change t ≤ u at hu
          change s+t ≤ s+u
          exact add_le_add_right hu _
        exact (((hw (s+t)).1).comp ((continuous_const.add continuous_id).continuousWithinAt) hmap).sub
          continuousWithinAt_const
      obtain ⟨t,ht,heq⟩ := hGood (x-U w) (Z w) hZr hc
      exact ⟨s+t,by positivity,by dsimp [U,Z] at heq; linarith⟩
    rw [← hLaw,Measure.map_apply (hU.prodMk hZ) hT] at hTm
    exact hTm.trans_le (measure_mono_ae hGoodPast)

  have realSourceEveryPointHitFromPositiveRayAndNonmonotoneBelowV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (a : ℝ) (ha : 0 ≤ a)
      (hRay : ∀ y : ℝ, a < y → 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = y})
      (hNot : ¬ ∀ᵐ w ∂P, Monotone (fun t => X t w)) :
      ∀ x : ℝ, 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x} := by
    intro x
    let Ωc := NullMeasurableSpace Ω P
    let Q := P.completion
    letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
    let pi : Ωc → Ω := fun w => w
    have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
    have hqmap : Measure.map pi Q = P := by
      ext A hA
      rw [Measure.map_apply hpi hA]
      rfl
    let Xc : NNReal → Ωc → ℝ := fun t w => X t w
    have hXc : IsRealLevyProcess Q Xc :=
      realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hqmap⟩ X hX
    let W (t : NNReal) (w : Ωc) := -Xc t w
    have hW : IsRealLevyProcess Q W := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 Q Xc hXc
    have hW' : ¬ ∀ᵐ w ∂Q, Antitone (fun t => W t w) := by
      intro hw
      apply hNot
      change ∀ᵐ w ∂Q, Monotone (fun t => Xc t w)
      exact hw.mono fun w H i j hij => neg_le_neg_iff.mp (H hij)
    obtain ⟨s,hs,hReach⟩ := realLevyNonAntitoneReachesEveryPositiveLevelV1 Q W hW hW' (a-x)
    have he : {w : Ωc | a-x < W s w} = {w : Ω | X s w < x-a} := by
      apply Set.ext
      intro w
      change a-x < -X s w ↔ X s w < x-a
      constructor <;> intro H <;> linarith
    rw [he] at hReach
    exact realSourcePointHitFromPositiveRayAndNegativeRestartV1 P X hX a ha hRay s x hReach

  have realCompoundPoissonProcessClosedUnderReflectionV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : NNReal → Ω → ℝ)
      (h : IsCompoundPoissonProcess P X) : IsCompoundPoissonProcess P (fun t w => -X t w) := by
    rcases h with h|⟨a,N,J,ha,hmN,hmJ,hN,hX,hiid,hi,hRest⟩
    · exact Or.inl (h.mono fun w hw t => neg_eq_zero.mpr (hw t))
    · rcases hRest with ⟨hN',hNI,hC⟩
      refine Or.inr ⟨a,N,fun i w => -J i w,ha,hmN,fun i => (hmJ i).neg,hN,?_,?_,?_,hN',hNI,?_⟩
      · filter_upwards [hX] with w hw t
        rw [hw t,Finset.sum_neg_distrib]
      · intro i j
        show P.map (Neg.neg ∘ J i) = P.map (Neg.neg ∘ J j)
        rw [← Measure.map_map measurable_neg (hmJ i),← Measure.map_map measurable_neg (hmJ j),hiid]
      · intro n A hA
        exact hi n (fun i => Neg.neg ⁻¹' A i) (fun i => (hA i).preimage measurable_neg)
      · intro k m times counts A hA
        exact hC k m times counts (fun i => Neg.neg ⁻¹' A i) (fun i => (hA i).preimage measurable_neg)

  have realLevyWithoutBoundedVariationTripletHasNeitherMonotoneDirectionV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (b : ℝ) (σ : NNReal) (Pi : Measure ℝ)
      (hT : IsLevyKhintchineTriplet P X b σ Pi)
      (hNon : ¬ IsCompoundPoissonProcess P X)
      (hUV : ¬ (σ = 0 ∧ (∫⁻ y in {y : ℝ | |y| < 1}, ENNReal.ofReal |y| ∂Pi) < ⊤)) :
      (¬ ∀ᵐ w ∂P, Monotone (fun t => X t w)) ∧
      (¬ ∀ᵐ w ∂P, Monotone (fun t => -X t w)) := by
    have hv (Z : NNReal → Ω → ℝ) (hZero : ∀ᵐ w ∂P, Z 0 w = 0)
        (hDiv : PositiveOccupationDiverges P Z) :
        ¬ ∀ᵐ w ∂P, Monotone (fun t => -Z t w) := by
      intro he
      have hm (t : NNReal) : P {w | 0 < Z t w} = 0 := by
        have hh : ∀ᵐ w ∂P, ¬ 0 < Z t w := by
          filter_upwards [he,hZero] with w hm hw
          have heq := hm (show 0 ≤ t from zero_le)
          change -Z 0 w ≤ -Z t w at heq
          rw [hw,neg_zero] at heq
          linarith
        rw [ae_iff] at hh
        simpa only [not_not] using hh
      unfold PositiveOccupationDiverges at hDiv
      simp only [hm,mul_zero,lintegral_zero] at hDiv
      exact ENNReal.zero_ne_top hDiv
    let d := b - ∫ x : ℝ in {x | |x| < 1}, x ∂Pi
    have hDiv := (Kyprianou.Ch06.positiveHalfLineRegularityClassification
      P X b d σ Pi hX hT (fun _ => rfl) hNon).2.mpr (Or.inl hUV)
    refine ⟨?_,hv X hX.2.1 hDiv⟩
    let Y (t : NNReal) (w : Ω) := -X t w
    let ν := Pi.map (fun y : ℝ => -y)
    have hY := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 P X hX
    have hTY := (realLevyTripletReflectedV1 P X b σ Pi hT).1
    have hNon' : ¬ IsCompoundPoissonProcess P Y := by
      intro hC
      exact hNon (by simpa only [Y,neg_neg] using realCompoundPoissonProcessClosedUnderReflectionV1 P Y hC)
    have hEq : (∫⁻ y in {y : ℝ | |y| < 1}, ENNReal.ofReal |y| ∂ν) =
        ∫⁻ y in {y : ℝ | |y| < 1}, ENNReal.ofReal |y| ∂Pi := by
      let K := {y : ℝ | |y| < 1}
      have hK : MeasurableSet K := measurableSet_lt continuous_abs.measurable measurable_const
      have hG : Measurable (K.indicator (fun y : ℝ => ENNReal.ofReal |y|)) :=
        (ENNReal.continuous_ofReal.comp continuous_abs).measurable.indicator hK
      rw [← lintegral_indicator hK,← lintegral_indicator hK]
      change (∫⁻ y, K.indicator (fun y => ENNReal.ofReal |y|) y ∂Pi.map Neg.neg) = _
      rw [lintegral_map hG measurable_neg]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ K
      · have hy' : -y ∈ K := by simpa [K,abs_neg] using hy
        rw [indicator_of_mem hy,indicator_of_mem hy',abs_neg]
      · have hy' : -y ∉ K := by simpa [K,abs_neg] using hy
        rw [indicator_of_notMem hy,indicator_of_notMem hy']
    have hUV' : ¬ (σ = 0 ∧ (∫⁻ y in {y : ℝ | |y| < 1}, ENNReal.ofReal |y| ∂ν) < ⊤) := by
      rwa [hEq]
    let dY := -b - ∫ x : ℝ in {x | |x| < 1}, x ∂ν
    have hDiv' := (Kyprianou.Ch06.positiveHalfLineRegularityClassification
      P Y (-b) dY σ ν hY hTY (fun _ => rfl) hNon').2.mpr (Or.inl hUV')
    simpa only [Y,neg_neg] using hv Y hY.2.1 hDiv'

  have additiveSetWithPositiveIntervalContainsUpperRayV1
      (C : Set ℝ) (hadd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x+y ∈ C)
      (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hI : Ioo a b ⊆ C) :
      ∃ A : ℝ, 0 ≤ A ∧ Ioi A ⊆ C := by
    have hb : 0 < b := ha.trans_lt hab
    obtain ⟨K,hK⟩ := exists_nat_gt (a/(b-a))
    have hKb : a < (K:ℝ)*(b-a) := (div_lt_iff₀ (sub_pos.mpr hab)).mp hK
    let N := K+1
    refine ⟨(N:ℝ)*a,mul_nonneg (Nat.cast_nonneg _) ha,?_⟩
    intro x hx
    have he : ∃ n : ℕ, N ≤ n ∧ x < (n:ℝ)*b := by
      obtain ⟨n,hn⟩ := exists_nat_gt (x/b)
      have h' : x < (n:ℝ)*b := (div_lt_iff₀ hb).mp hn
      refine ⟨n+N,by omega,h'.trans_le ?_⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ n+N by omega)) hb.le
    let n := Nat.find he
    obtain ⟨hn,hxb⟩ := Nat.find_spec he
    change N ≤ n at hn
    change x < (n:ℝ)*b at hxb
    have hn0 : n ≠ 0 := by
      intro h; rw [h] at hn
      omega
    have hxa : (n:ℝ)*a < x := by
      by_cases hN : n = N
      · rwa [hN]
      · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hmN : N ≤ m := by omega
        have h' : (m:ℝ)*b ≤ x := by
          by_contra! h'
          exact Nat.find_min he (by omega) ⟨hmN,h'⟩
        have hmK : (K:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show K ≤ m by omega)
        have hma : (n:ℝ)*a < (m:ℝ)*b := by
          rw [hm,Nat.cast_succ]
          nlinarith [mul_le_mul_of_nonneg_right hmK (sub_nonneg.mpr hab.le)]
        exact hma.trans_le h'
    have hnpos : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    let y := x/(n:ℝ)
    have hy : y ∈ C := hI ⟨(lt_div_iff₀ hnpos).mpr (by simpa [mul_comm] using hxa),
      (div_lt_iff₀ hnpos).mpr (by simpa only [mul_comm b (n:ℝ)] using hxb)⟩
    have hm (j : ℕ) : ((j+1:ℕ):ℝ)*y ∈ C := by
      induction j with
      | zero => simpa using hy
      | succ j ih =>
        simpa only [Nat.cast_succ,add_mul,one_mul] using hadd ih hy
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hh : (n:ℝ)*y ∈ C := by rw [hj]; exact hm j
    have hyx : (n:ℝ)*y=x := by dsimp [y]; field_simp [hnpos.ne'] <;> ring
    rwa [hyx] at hh

  have additiveSetWithAnyOpenIntervalContainsOneOpenRayV1
      (C : Set ℝ) (hadd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x+y ∈ C)
      (a b : ℝ) (hab : a < b) (hI : Ioo a b ⊆ C) :
      (∃ A : ℝ, 0 ≤ A ∧ Ioi A ⊆ C) ∨ (∃ A : ℝ, A ≤ 0 ∧ Iio A ⊆ C) := by
    by_cases hb : 0 < b
    · apply Or.inl
      apply additiveSetWithPositiveIntervalContainsUpperRayV1 C hadd (max a 0) b (le_max_right ..) (max_lt hab hb)
      intro x hx
      exact hI ⟨(le_max_left a 0).trans_lt hx.1,hx.2⟩
    · let D := {x : ℝ | -x ∈ C}
      have hD : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x+y ∈ D := by
        intro x y hx hy
        change -(x+y) ∈ C
        rw [neg_add]
        exact hadd hx hy
      have hDI : Ioo (-b) (-a) ⊆ D := by
        intro x hx
        exact hI ⟨by linarith [hx.2],by linarith [hx.1]⟩
      obtain ⟨A,hA,hDA⟩ := additiveSetWithPositiveIntervalContainsUpperRayV1 D hD (-b) (-a)
        (by linarith) (by linarith) hDI
      refine Or.inr ⟨-A,by linarith,?_⟩
      intro x hx
      have h := hDA (show -x ∈ Ioi A from by change x < -A at hx; change A < -x; linarith)
      simpa only [D,mem_setOf_eq,neg_neg] using h

  have measurableAdditivePositiveMeasureSetContainsOpenIntervalV1
      (C : Set ℝ) (hC : MeasurableSet C) (hpos : 0 < volume C)
      (hadd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x+y ∈ C) :
      ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ C := by
    classical
    let S (z : ℝ) := C ∩ (fun t : ℝ => z-t) ⁻¹' C
    have hS (z : ℝ) : MeasurableSet (S z) :=
      hC.inter (hC.preimage (measurable_const.sub measurable_id))
    have he : ∃ z, 0 < volume (S z) := by
      by_contra! hz
      let H (z t : ℝ) : ℝ≥0∞ := if t ∈ C ∧ z-t ∈ C then 1 else 0
      have hH : Measurable (Function.uncurry H) :=
        Measurable.ite ((hC.preimage measurable_snd).inter
          (hC.preimage (measurable_fst.sub measurable_snd))) measurable_const measurable_const
      have hleft (z : ℝ) : (∫⁻ t, H z t) = 0 := by
        have he : (fun t => H z t) = (S z).indicator (fun _ => 1) := by
          funext t
          by_cases ht : t ∈ S z
          · rw [indicator_of_mem ht]; exact if_pos ht
          · rw [indicator_of_notMem ht]; exact if_neg ht
        rw [he,lintegral_indicator (hS z),lintegral_one,Measure.restrict_apply_univ,
          nonpos_iff_eq_zero.mp (hz z)]
      have hright (t : ℝ) : (∫⁻ z, H z t) = C.indicator (fun _ => volume C) t := by
        by_cases ht : t ∈ C
        · rw [indicator_of_mem ht]
          have he : (fun z => H z t) = ((fun z : ℝ => z-t) ⁻¹' C).indicator (fun _ => 1) := by
            funext z
            by_cases hzt : z-t ∈ C
            · have he : z ∈ (fun z : ℝ => z-t) ⁻¹' C := hzt
              rw [indicator_of_mem he]
              exact if_pos ⟨ht,hzt⟩
            · have he : z ∉ (fun z : ℝ => z-t) ⁻¹' C := hzt
              rw [indicator_of_notMem he]
              exact if_neg (fun h => hzt h.2)
          have hp : MeasurePreserving (fun z : ℝ => z-t) volume volume := by
            simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)
          rw [he,lintegral_indicator (hC.preimage hp.measurable),lintegral_one,Measure.restrict_apply_univ]
          exact hp.measure_preimage hC.nullMeasurableSet
        · rw [indicator_of_notMem ht]
          have he : (fun z => H z t) = fun _ => 0 := by funext z; exact if_neg (fun h => ht h.1)
          rw [he,lintegral_zero]
      have hbad : (0:ℝ≥0∞) = volume C * volume C := by
        calc
          _ = ∫⁻ z, ∫⁻ t, H z t := by simp_rw [hleft,lintegral_zero]
          _ = ∫⁻ t, ∫⁻ z, H z t := lintegral_lintegral_swap hH.aemeasurable
          _ = _ := by
            simp_rw [hright,lintegral_indicator hC,lintegral_const,Measure.restrict_apply_univ]
      exact (ENNReal.mul_pos hpos.ne' hpos.ne').ne' hbad.symm
    obtain ⟨z,hz⟩ := he
    have hn : S z - S z ∈ 𝓝 (0:ℝ) := by
      first
      | exact Measure.sub_mem_nhds_zero_of_addHaar_pos volume (S z) (hS z) hz
      | exact sub_mem_nhds_zero_of_addHaar_pos volume (S z) (hS z) hz
      | exact Measure.sub_mem_nhds_zero_of_haar_pos volume (S z) (hS z) hz
      | exact sub_mem_nhds_zero_of_haar_pos volume (S z) (hS z) hz
      | exact Measure.sub_mem_nhds_zero_of_add_haar_pos volume (S z) (hS z) hz
      | exact sub_mem_nhds_zero_of_add_haar_pos volume (S z) (hS z) hz
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hn
    refine ⟨z-r,z+r,by linarith,?_⟩
    intro y hy
    have hm : y-z ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    obtain ⟨u,hu,v,hv,heq⟩ := Set.mem_sub.mp (hR hm)
    have hh : u+(z-v) ∈ C := hadd hu.1 hv.2
    rwa [show u+(z-v)=y by linarith] at hh

  have scaledIntervalOccupationLowerBoundsForcePositiveIntegralOfHitLimitV1
      (M : Measure ℝ) [IsFiniteMeasure M]
      (a b : ℝ) (hmass : 0 < M (Icc a b))
      (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr1 : ∀ n, r n ≤ 1)
      (B : ℝ≥0∞) (hB : B ≠ ⊤)
      (H : ℕ → ℝ → ℝ≥0∞) (hHm : ∀ n, Measurable (H n))
      (hH1 : ∀ n x, H n x ≤ 1) (L : ℝ → ℝ≥0∞) (hLm : Measurable L)
      (hLim : ∀ x, Tendsto (fun n => H n x) atTop (𝓝 (L x)))
      (hbound : ∀ n, ∀ᵐ x ∂volume, ENNReal.ofReal ((r n)⁻¹) *
        M (Icc (x-r n) (x+r n)) ≤ B * H n x) :
      0 < ∫⁻ x, L x ∂volume := by
    classical
    let I := Icc (a-1) (b+1)
    let V := volume.restrict I
    have hI : MeasurableSet I := measurableSet_Icc
    letI : IsFiniteMeasure V := ⟨by simp [V,I,Measure.restrict_apply_univ,Real.volume_Icc]⟩
    have hAvg (n : ℕ) : (2:ℝ≥0∞) * M (Icc a b) ≤ B * ∫⁻ x, H n x ∂V := by
      let c := ENNReal.ofReal ((r n)⁻¹)
      let g (x y : ℝ) : ℝ≥0∞ := if y ∈ Icc (x-r n) (x+r n) then c else 0
      have hg : Measurable (Function.uncurry g) := by
        apply Measurable.ite
        · exact (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
        · exact measurable_const
        · exact measurable_const
      have hleft (x : ℝ) : (∫⁻ y, g x y ∂M) = c * M (Icc (x-r n) (x+r n)) := by
        have h : (fun y => g x y) = (Icc (x-r n) (x+r n)).indicator (fun _ => c) := by
          funext y
          by_cases hy : y ∈ Icc (x-r n) (x+r n)
          · rw [indicator_of_mem hy]; exact if_pos hy
          · rw [indicator_of_notMem hy]; exact if_neg hy
        rw [h]
        rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
      have hswap (x y : ℝ) : y ∈ Icc (x-r n) (x+r n) ↔ x ∈ Icc (y-r n) (y+r n) := by
        constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
      have hright (y : ℝ) (hy : y ∈ Icc a b) : (∫⁻ x, g x y ∂V) = 2 := by
        have hS : Icc (y-r n) (y+r n) ⊆ I := by
          rintro x ⟨hx₁,hx₂⟩
          exact ⟨by linarith [hy.1,hr1 n],by linarith [hy.2,hr1 n]⟩
        have h : (fun x => g x y) = (Icc (y-r n) (y+r n)).indicator (fun _ => c) := by
          funext x
          by_cases hx : x ∈ Icc (y-r n) (y+r n)
          · rw [indicator_of_mem hx]; exact if_pos ((hswap x y).mpr hx)
          · rw [indicator_of_notMem hx]; exact if_neg (fun hp => hx ((hswap x y).mp hp))
        rw [h]
        rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
        rw [show V = volume.restrict I from rfl,Measure.restrict_apply measurableSet_Icc,
          inter_eq_left.mpr hS,Real.volume_Icc]
        have he : y+r n-(y-r n)=2*r n := by ring
        rw [he,show c = ENNReal.ofReal ((r n)⁻¹) from rfl,← ENNReal.ofReal_mul (inv_nonneg.mpr (hr n).le)]
        rw [show (r n)⁻¹*(2*r n) = 2 from by field_simp [(hr n).ne'] <;> ring]
        norm_num
      calc
        _ = ∫⁻ y, (Icc a b).indicator (fun _ => (2:ℝ≥0∞)) y ∂M := by
          rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ]
        _ ≤ ∫⁻ y, ∫⁻ x, g x y ∂V ∂M := by
          apply lintegral_mono
          intro y
          change (Icc a b).indicator (fun _ => (2:ℝ≥0∞)) y ≤ ∫⁻ x, g x y ∂V
          by_cases hy : y ∈ Icc a b
          · rw [indicator_of_mem hy,hright y hy]
          · rw [indicator_of_notMem hy]
            exact bot_le
        _ = ∫⁻ x, ∫⁻ y, g x y ∂M ∂V := (lintegral_lintegral_swap hg.aemeasurable).symm
        _ ≤ ∫⁻ x, B * H n x ∂V := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (hbound n)] with x hx
          change (∫⁻ y, g x y ∂M) ≤ B * H n x
          rw [hleft x]
          exact hx
        _ = _ := lintegral_const_mul' B (H n) hB
    by_contra! hh
    have hzero : (∫⁻ x, L x ∂volume) = 0 := nonpos_iff_eq_zero.mp hh
    have hae := (lintegral_eq_zero_iff hLm).mp hzero
    have hl : Tendsto (fun n => ∫⁻ x, H n x ∂V) atTop (𝓝 (0:ℝ≥0∞)) := by
      rw [← lintegral_zero]
      apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
      · exact Eventually.of_forall hHm
      · exact Eventually.of_forall (fun n => Eventually.of_forall (hH1 n))
      · rw [lintegral_one]
        exact measure_ne_top _ _
      · filter_upwards [ae_restrict_of_ae hae] with x hx
        have he : L x = 0 := hx
        simpa only [he] using hLim x
    have ht : Tendsto (fun n => B * (∫⁻ x, H n x ∂V)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (Or.inr hB)
    have he : (2:ℝ≥0∞) * M (Icc a b) ≤ 0 :=
      ge_of_tendsto ht (Eventually.of_forall hAvg)
    exact not_lt_of_ge he (ENNReal.mul_pos (by norm_num) hmass.ne')

  have dyadicResolventBoundForcesPositiveIntegratedDiscountV1
      (M : Measure ℝ) [IsProbabilityMeasure M] (C : ℝ≥0∞) (hC : C ≠ ⊤)
      (hMass : ∀ n : ℕ, ENNReal.ofReal ((2:ℝ)^n) * M {x | |x| ≤ (((2:ℝ)^n)⁻¹)} ≤ C)
      (h : ℝ → ℝ≥0∞) (hh : Measurable h)
      (G : ℕ → ℝ → ℝ≥0∞) (hGm : ∀ n, Measurable (G n)) (hG1 : ∀ n x, G n x ≤ 1)
      (hGl : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x)))
      (hUpper : ∀ n, ∀ᵐ x ∂volume, let r := ((2:ℝ)^(n+1))⁻¹
        M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) :
      0 < ∫⁻ x, h x ∂volume := by
    classical
    have hset (r : ℝ) : {x : ℝ | |x| ≤ r} = Icc (-r) r := by
      apply Set.ext
      intro x
      change |x| ≤ r ↔ -r ≤ x ∧ x ≤ r
      exact abs_le
    have hM : M ≠ 0 := by
      intro h0
      have h1 : M univ = 1 := measure_univ
      simpa [h0] using h1
    obtain ⟨N,hN⟩ := exists_pos_ball (μ := M) (0:ℝ) hM
    have hmass : 0 < M (Icc (-(N:ℝ)) N) :=
      hN.trans_le (measure_mono (fun x hx => by
        change dist x 0 < (N:ℝ) at hx
        rw [Real.dist_eq,sub_zero] at hx
        exact abs_le.mp hx.le))
    let r (n : ℕ) : ℝ := ((2:ℝ)^(n+1))⁻¹
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr1 (n : ℕ) : r n ≤ 1 := by
      dsimp [r]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℝ)^(n+1))
    have he (n : ℕ) : 2 * r n = ((2:ℝ)^n)⁻¹ := by
      dsimp [r]
      rw [pow_succ]
      have hp : (2:ℝ)^n ≠ 0 := by positivity
      field_simp [hp] <;> ring
    have hd (n : ℕ) : ENNReal.ofReal ((r n)⁻¹) = 2 * ENNReal.ofReal ((2:ℝ)^n) := by
      dsimp [r]
      rw [inv_inv,pow_succ,mul_comm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hbound (n : ℕ) : ∀ᵐ x ∂volume,
        ENNReal.ofReal ((r n)⁻¹) * M (Icc (x-r n) (x+r n)) ≤ (2*C) * G n x := by
      filter_upwards [hUpper n] with x hx
      change M (Icc (x-r n) (x+r n)) ≤ G n x * M (Icc (-(2*r n)) (2*r n)) at hx
      calc
        _ ≤ ENNReal.ofReal ((r n)⁻¹) * (G n x * M (Icc (-(2*r n)) (2*r n))) := by gcongr
        _ = (2 * (ENNReal.ofReal ((2:ℝ)^n) *
            M {x | |x| ≤ (((2:ℝ)^n)⁻¹)})) * G n x := by rw [hd, he, hset]; ac_rfl
        _ ≤ (2*C) * G n x := by gcongr <;> exact hMass n
    exact scaledIntervalOccupationLowerBoundsForcePositiveIntegralOfHitLimitV1
      M (-(N:ℝ)) N hmass r hr hr1 (2*C) (ENNReal.mul_ne_top (by norm_num) hC)
      G hGm hG1 h hh hGl hbound
  intro hUV hI
  have hΨ' (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
        Complex.exp (-((t : ℝ) : ℂ) * Psi θ) := by
    simpa only [Complex.ofReal_mul,mul_assoc] using hPsi t θ
  obtain ⟨M,hMp,hMchar,hM⟩ := unitExponentialObservationCharacteristicLawV2 P X Psi hX hΨ'
  letI : IsProbabilityMeasure M := hMp
  have hp0 (θ : ℝ) : 0 ≤ (Psi θ).re := by
    have hh := congrArg norm (hΨ' 1 θ)
    simp only [NNReal.coe_one, Complex.ofReal_one, neg_mul, one_mul, Complex.norm_exp, Complex.neg_re] at hh
    have he : ‖∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X 1 w : ℂ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp [Complex.norm_exp, Complex.mul_re,Complex.mul_im]
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp (hh ▸ he))
  have hPos (θ : ℝ) : 0 ≤ (charFun M θ).re := by
    rw [hMchar,Complex.inv_re,Complex.add_re,Complex.one_re]
    exact div_nonneg (by linarith [hp0 θ]) (Complex.normSq_nonneg _)
  have hI' : Integrable (fun θ => (charFun M θ).re) volume := by
    simpa only [hMchar,one_div] using hI
  obtain ⟨B,hB,hMass⟩ := (nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1 M hPos).mp hI'
  obtain ⟨h,G,hm,hE,hGm,hG1,hGl,hLower,hUpper⟩ :=
    unitResolventDiscountedPointAndIntervalEntranceBoundsV1 P X hX M hM
  have hInt := dyadicResolventBoundForcesPositiveIntegratedDiscountV1 M B hB hMass h hm G hGm hG1 hGl hUpper
  let C := {x : ℝ | 0 < P {w : Omega | ∃ t : NNReal, 0 < t ∧ X t w = x}}
  have hCe : C = {x | 0 < h x} := Set.ext (fun x => (hE x).symm)
  have hCm : MeasurableSet C := by
    rw [hCe]
    exact measurableSet_lt measurable_const hm
  have hCp : 0 < volume C := by
    rw [lintegral_pos_iff_support hm] at hInt
    rw [hCe]
    simpa only [pos_iff_ne_zero, Function.support] using hInt
  have hAdd : ∀ ⦃x y⦄, x ∈ C → y ∈ C → x+y ∈ C :=
    fun {x y} hx hy => realSourcePositivePointHittingLocusAdditiveV1 P X hX x y hx hy
  obtain ⟨a,b',hab,ha⟩ := measurableAdditivePositiveMeasureSetContainsOpenIntervalV1 C hCm hCp hAdd
  have hUV' : ¬ (sigma2 = 0 ∧ (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤) := by
    rintro ⟨hS,hV⟩
    rcases hUV with hs|hv
    · exact hs.ne' hS
    · exact hv hV
  obtain ⟨hn,hn'⟩ := realLevyWithoutBoundedVariationTripletHasNeitherMonotoneDirectionV1 P X hX b sigma2 Pi
    hTriplet hNonCompound hUV'
  apply eq_univ_of_forall
  intro x
  change x ∈ C
  rcases additiveSetWithAnyOpenIntervalContainsOneOpenRayV1 C hAdd a b' hab ha with ⟨A,hA,hR⟩|⟨A,hA,hR⟩
  · exact realSourceEveryPointHitFromPositiveRayAndNonmonotoneBelowV1 P X hX A hA (fun y hy => hR hy) hn x
  · let Y (t : NNReal) (w : Omega) := -X t w
    have hY : IsRealLevyProcess P Y := Kyprianou.Ch06.Bridges.negRealLevyProcessV2 P X hX
    have hYR (y : ℝ) (hy : -A < y) : 0 < P {w | ∃ t : NNReal, 0 < t ∧ Y t w = y} := by
      have hh := hR (show -y ∈ Iio A from by change -y < A; linarith)
      change 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = -y} at hh
      simpa only [Y,neg_eq_iff_eq_neg] using hh
    have hh := realSourceEveryPointHitFromPositiveRayAndNonmonotoneBelowV1 P Y hY (-A) (neg_nonneg.mpr hA)
      hYR hn' (-x)
    change 0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x}
    simpa only [Y,neg_inj] using hh
