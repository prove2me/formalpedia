-- Prove2me | solution 2 for Kyprianou.Ch07.gaussianComponentUpwardCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:58:13.882623+00:00
-- url     : https://prove2.me/submissions/4b394890-97c6-4ce9-835c-16a208a73a8a

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem compoundPoissonHasZeroQuadraticCharacteristicSlopeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ) (σ : NNReal)
    (hX : IsRealLevyProcess P X) (hCP : IsCompoundPoissonProcess P X)
    (hψ : ∀ (t : NNReal) (θ : ℝ), (∫ w, Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)) ∂P) =
       Complex.exp (-((t:ℝ):ℂ)*ψ θ))
    (hLim : Tendsto (fun θ : ℝ => ψ θ / ((θ^2:ℝ):ℂ)) atTop (𝓝 (((σ:ℝ)/2:ℝ):ℂ))) :
    σ = 0 := by
  classical
  obtain ⟨r,hr⟩ : ∃ r : NNReal, ∀ t : NNReal,
      ENNReal.ofReal (Real.exp (-((r:ℝ)*(t:ℝ)))) ≤ P {w | X t w = 0} := by
    rcases hCP with h | ⟨r,N,Y,hr,hN,hY,hPo,hRep,_⟩
    · refine ⟨0,?_⟩
      intro t
      have hh : P {w | X t w = 0} = 1 := by
        rw [← measure_univ (μ := P)]
        apply measure_congr
        filter_upwards [h] with w hw
        change (X t w = 0) = (w ∈ (univ : Set Ω))
        simp [hw t]
      simp [hh]
    · refine ⟨r,?_⟩
      intro t
      have h0 := hPo t 0
      have hsub : {w | N t w = 0} ≤ᵐ[P] {w | X t w = 0} := by
        filter_upwards [hRep] with w hw hw0
        change N t w = 0 at hw0
        change X t w = 0
        rw [hw t, hw0,Finset.range_zero,Finset.sum_empty]
      have hm := measure_mono_ae hsub
      rw [h0,poissonMeasure_singleton] at hm
      simpa [NNReal.coe_mul] using hm
  let T (θ : ℝ) : NNReal := ⟨(θ^2)⁻¹, inv_nonneg.mpr (sq_nonneg θ)⟩
  let G (θ : ℝ) (w : Ω) : ℂ := Complex.exp (Complex.I*((θ*X (T θ) w:ℝ):ℂ))
  let H (θ : ℝ) : ℂ := ∫ w, G θ w ∂P
  have hpow : Tendsto (fun θ : ℝ => θ^2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨max 1 b,?_⟩
    intro a ha
    have h1 := (le_max_left 1 b).trans ha
    have hb := (le_max_right 1 b).trans ha
    nlinarith
  have hT : Tendsto (fun θ : ℝ => (T θ:ℝ)) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hpow
  have hBn (θ : ℝ) (w : Ω) : ‖G θ w‖ = 1 := by
    dsimp [G]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hcf (θ : ℝ) : ‖H θ-1‖ ≤ 2*(1-Real.exp (-((r:ℝ)*(T θ:ℝ)))) := by
    let A : Set Ω := {w | X (T θ) w ≠ 0}
    have hAm : MeasurableSet A := (measurableSet_eq_fun (hX.1 _) measurable_const).compl
    have hg : Measurable (G θ) := by
      dsimp [G]
      exact (((Complex.continuous_ofReal.measurable.comp ((hX.1 _).const_mul _)).const_mul _).cexp)
    have hInt : Integrable (G θ) P := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall (fun w => by rw [hBn]))
    have hDiff : Integrable (fun w => G θ w - 1) P := hInt.sub (integrable_const _)
    have hBound : ∀ w, ‖G θ w-1‖ ≤ A.indicator (fun _ => (2:ℝ)) w := by
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        calc
          _ ≤ ‖G θ w‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
          _ = 2 := by norm_num [hBn]
      · have hz : X (T θ) w = 0 := by
          by_contra! h; exact hw h
        simp [Set.indicator_of_notMem hw,G,hz]
    have hp : Real.exp (-((r:ℝ)*(T θ:ℝ))) ≤ P.real {w | X (T θ) w = 0} := by
      have he := ENNReal.toReal_mono (measure_ne_top P _) (hr (T θ))
      simpa [Measure.real,Real.exp_nonneg] using he
    have hmc : P.real A = 1-P.real {w | X (T θ) w = 0} := by
      have hset : A = {w | X (T θ) w = 0}ᶜ := rfl
      have hs : MeasurableSet {w | X (T θ) w = 0} :=
        measurableSet_eq_fun (hX.1 _) measurable_const
      rw [hset,measureReal_compl hs]
      simp
    calc
      ‖H θ-1‖ = ‖∫ w, G θ w-1 ∂P‖ := by rw [integral_sub hInt (integrable_const _)]; simp [H]
      _ ≤ ∫ w, ‖G θ w-1‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ w, A.indicator (fun _ => (2:ℝ)) w ∂P :=
        integral_mono hDiff.norm ((integrable_const _).indicator hAm) hBound
      _ = P.real A * 2 := by
        rw [integral_indicator hAm,integral_const]
        simp [Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
      _ ≤ 2*(1-Real.exp (-((r:ℝ)*(T θ:ℝ)))) := by rw [hmc]; linarith
  have hBoundT : Tendsto (fun θ : ℝ => 2*(1-Real.exp (-((r:ℝ)*(T θ:ℝ))))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun θ : ℝ => -((r:ℝ)*(T θ:ℝ))) atTop (𝓝 0) := by
      simpa using (hT.const_mul (r:ℝ)).neg
    have ht := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).const_mul (2:ℝ)
  have hOne : Tendsto H atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    exact squeeze_zero (fun θ => norm_nonneg _) hcf hBoundT
  have hLimit := (hLim.neg.cexp)
  have hForm (θ : ℝ) : Complex.exp (-(ψ θ / ((θ^2:ℝ):ℂ))) = H θ := by
    rw [show H θ = Complex.exp (-((T θ:ℝ):ℂ)*ψ θ) from hψ (T θ) θ]
    change _ = Complex.exp (-(((θ^2)⁻¹:ℝ):ℂ)*ψ θ)
    rw [Complex.ofReal_inv]
    congr 1
    ring
  have h := tendsto_nhds_unique (hLimit.congr hForm) hOne
  have heq := congrArg norm h
  simp [Complex.norm_exp] at heq
  exact heq

private theorem compoundPoissonReflectedLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : NNReal → Ω → ℝ)
    (h : IsCompoundPoissonProcess P X) :
    IsCompoundPoissonProcess P (fun t w => -X t w) := by
  rcases h with h | ⟨r,N,Y,hr,hN,hY,hPo,hRep,hEq,hInd,hStat,hIncr,hMix⟩
  · left
    filter_upwards [h] with w hw t
    simp [hw t]
  · right
    refine ⟨r,N,fun i w => -Y i w,hr,hN,fun i => (hY i).neg,hPo,?_,?_,?_,hStat,hIncr,?_⟩
    · filter_upwards [hRep] with w hw t
      rw [hw t,Finset.sum_neg_distrib]
    · intro i j
      let neg : ℝ → ℝ := fun x => -x
      change P.map (neg ∘ Y i) = P.map (neg ∘ Y j)
      rw [← Measure.map_map measurable_neg (hY i),← Measure.map_map measurable_neg (hY j),hEq i j]
    · intro n A hA
      let B (i : Fin n) : Set ℝ := (fun x : ℝ => -x) ⁻¹' A i
      exact hInd n B (fun i => measurable_neg (hA i))
    · intro k m times counts A hA
      let B (i : Fin m) : Set ℝ := (fun x : ℝ => -x) ⁻¹' A i
      exact hMix k m times counts B (fun i => measurable_neg (hA i))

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

private theorem bochnerIntegralPreservedByCompletionV1
    {Omega E : Type} [m : MeasurableSpace Omega]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure Omega) (f : Omega → E) :
    (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
  classical
  let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply @Measure.ext Omega m
    intro B hB
    exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
  by_cases h : AEStronglyMeasurable f P
  · have h' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr h
    exact (integral_trim_ae hle h').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  · have hc : ¬ AEStronglyMeasurable (fun w : NullMeasurableSpace Omega P => f w) P.completion := by
      intro he
      have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) := by
        exact he.stronglyMeasurable_mk.measurable.congr_ae he.ae_eq_mk.symm
      have hn : NullMeasurable f P := fun B hB => hm hB
      exact h hn.aemeasurable.aestronglyMeasurable
    rw [integral_undef (fun hw => hc hw.aestronglyMeasurable),
      integral_undef (fun hw => h hw.aestronglyMeasurable)]


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi) :
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    let unboundedPureJump : Prop :=
      sigma2 = 0 ∧ ¬ finiteVariationJumpMass
    let mixedJumpCriterion : Prop :=
      (∫⁻ x : Real in Set.Ioo 0 1,
         (ENNReal.ofReal x * Pi (Set.Ioi x)) /
         (∫⁻ u : Real in Set.Ioo 0 x,
            Pi (Set.Ioo (-1) (-u)) ∂volume) ∂volume) < ⊤
    0 < sigma2 →
      0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 := by
  dsimp only
  intro hσ
  classical
  let Q := P.completion
  let Ωc := NullMeasurableSpace Omega P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  let ψ (θ : ℝ) : ℂ := -(Complex.I * ((b*θ:ℝ):ℂ) - (((sigma2:ℝ)*θ^2/2:ℝ):ℂ) +
    ∫ a, (Complex.exp (Complex.I*((θ*a:ℝ):ℂ)) - 1 -
      (if |a| < 1 then Complex.I*((θ*a:ℝ):ℂ) else 0)) ∂Pi)
  have hψP (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)) ∂P) =
      Complex.exp (-((t:ℝ):ℂ)*ψ θ) := by
    simpa only [ψ,neg_mul_neg] using hTriplet.2.2.2 t θ
  have hψQ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*Xc t w:ℝ):ℂ)) ∂Q) =
      Complex.exp (-((t:ℝ):ℂ)*ψ θ) :=
    (bochnerIntegralPreservedByCompletionV1 P
      (fun w => Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)))).trans (hψP t θ)
  have hLim : Tendsto (fun θ : ℝ => ψ θ / ((θ^2:ℝ):ℂ)) atTop (𝓝 (((sigma2:ℝ)/2:ℝ):ℂ)) := by
    have h : Tendsto (fun θ : ℝ => |θ|) atTop atTop := tendsto_atTop_atTop.mpr
      fun a => ⟨a,fun x hx => hx.trans (le_abs_self x)⟩
    have hi : Tendsto (fun θ : ℝ => θ) atTop (comap (fun θ : ℝ => |θ|) atTop) :=
      tendsto_comap_iff.mpr h
    exact (gaussianHighFrequencyCoefficientOfRealTripletV1 P X b sigma2 Pi ψ hTriplet hψP).comp hi
  have hNC : ¬ IsCompoundPoissonProcess Q Xc := fun hc =>
    hσ.ne' (compoundPoissonHasZeroQuadraticCharacteristicSlopeV1 Q Xc ψ sigma2 hXc hc hψQ hLim)
  let Y (t : NNReal) (w : Omega) := -X t w
  let Yc (t : NNReal) (w : Ωc) := -Xc t w
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hNCy : ¬ IsCompoundPoissonProcess P Y := by
    intro h
    apply hNonCompound
    simpa only [Y,neg_neg] using compoundPoissonReflectedLawV1 P Y h
  have hNCyc : ¬ IsCompoundPoissonProcess Q Yc := by
    intro h
    apply hNC
    simpa only [Yc,neg_neg] using compoundPoissonReflectedLawV1 Q Yc h
  have hYtrip := (realLevyTripletReflectedV1 P X b sigma2 Pi hTriplet).1
  have hO (Z : NNReal → Omega → ℝ) (e : ℝ) (ν : Measure ℝ)
      (hZ : IsRealLevyProcess P Z) (hNon : ¬ IsCompoundPoissonProcess P Z)
      (htrip : IsLevyKhintchineTriplet P Z e sigma2 ν) : IsRegularFor P Z 0 (Ioi 0) := by
    let d := e - ∫ x in {x : ℝ | |x| < 1}, x ∂ν
    have h := Kyprianou.Ch06.positiveHalfLineRegularityClassification P Z e d sigma2 ν hZ htrip
      (fun _ => rfl) hNon
    exact h.1.mpr (h.2.mpr (Or.inl (fun v => hσ.ne' v.1)))
  have hClosed (Z : NNReal → Omega → ℝ) (hO : IsRegularFor P Z 0 (Ioi 0)) :
      IsRegularFor P Z 0 (Ici 0) := by
    unfold IsRegularFor at hO ⊢
    apply le_antisymm (prob_le_one) ?_
    rw [← hO]
    apply measure_mono
    intro w hw
    change firstEntranceTime Z 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime Z 0 (Ici 0) w = 0
    apply le_antisymm _ (show (0 : WithTop NNReal) ≤ _ from bot_le)
    change firstEntranceTime Z 0 (Ici 0) w ≤ (0 : WithTop NNReal)
    rw [← hw]
    unfold firstEntranceTime
    apply sInf_le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht.1,Ioi_subset_Ici_self ht.2⟩,rfl⟩
  have hRc : IsRegularFor Q Xc 0 (Ici 0) := hClosed X (hO X b Pi hX hNonCompound hTriplet)
  have hDc : IsRegularFor Q Yc 0 (Ici 0) := hClosed Y (hO Y (-b) _ hY hNCy hYtrip)
  exact ((gaussianTwoSidedCreepingForBothRegularLaddersV1 Q Xc ψ sigma2
    hXc hNC hNCyc hRc hDc hψQ hLim).mpr hσ).1
