-- Prove2me | solution 1 for Kyprianou.Ch07.exponentialSkeletonOccupationAndCharacteristicV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:04:33.872235+00:00
-- url     : https://prove2.me/submissions/dae3c80e-f9ed-4d6d-94dc-903cf7f17dac

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
import Theorems.hex_73.hex_46.Thm_Kyprianou_Ch06_gammaComplexMomentGeneratingFunction
import Mathlib.Probability.Distributions.Gamma
import Definitions.hex_cd.hex_8f.Def_levy_foundations_arrivalGammaDensity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Theorems.hex_3a.hex_74.Thm_Kyprianou_Ch07_gammaSkeletonRewardsRecoverContinuousOccupationV2
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch07
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExponent : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (theta : Complex) * (X t omega : Complex)) ∂P) =
      Complex.exp (-((t : Real) : Complex) * Psi theta)) :
    ∃ (M : Measure ℝ) (_ : IsProbabilityMeasure M),
      (∀ θ, charFun M θ = (1 + Psi θ)⁻¹) ∧
      ∀ a : ℝ, 0 < a → (∫⁻ w, occupationTime X a w ∂P) =
        ∑' n : ℕ, (Measure.pi (fun _ : Fin (n + 1) => M))
          {z | |∑ i, z i| < a} := by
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
  have integerGammaObservationCharacteristicLawV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (Psi : ℝ → ℂ) (n : ℕ)
      (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
      (hPsi : ∀ (t : NNReal) (θ : ℝ),
        (∫ w, Complex.exp (Complex.I * (θ : ℂ) * (X t w : ℂ)) ∂P) =
          Complex.exp (-((t : ℝ) : ℂ) * Psi θ)) :
      ∃ (M : Measure ℝ) (_ : IsProbabilityMeasure M),
        (∀ θ, charFun M θ = ((1 + Psi θ)⁻¹)^(n+1)) ∧
        ∀ B : Set ℝ, MeasurableSet B → M B =
          ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂gammaMeasure ((n:ℝ)+1) 1 := by
    let V : Measure ℝ := gammaMeasure ((n:ℝ)+1) 1
    letI : IsProbabilityMeasure V := isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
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
        unfold V gammaMeasure
        rw [withDensity_apply _ measurableSet_Iio]
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
        change t < 0 at ht
        simp [gammaPDF, gammaPDFReal, not_le.mpr ht]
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
      have hz : (-(Psi θ)).re < 1 := by rw [Complex.neg_re]; linarith
      have hgamma := Kyprianou.Ch06.gammaComplexMomentGeneratingFunction ((n:ℝ)+1) 1
        (by positivity) (by norm_num) (-(Psi θ)) hz
      change (∫ t : ℝ, Complex.exp (-(Psi θ)*(t:ℂ)) ∂V) =
        ((1:ℂ) / (1 - -(Psi θ))) ^ (((n:ℝ)+1:ℝ):ℂ) at hgamma
      rw [sub_neg_eq_add, one_div] at hgamma
      have hcast : (((n:ℝ)+1:ℝ):ℂ) = ((n+1:ℕ):ℂ) := by push_cast; rfl
      rw [hcast, Complex.cpow_natCast] at hgamma
      exact hgamma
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
  have gammaPDFArrivalOneEqualityV1 (n : ℕ) (x : ℝ) :
      gammaPDF ((n:ℝ)+1) 1 x = LevyFoundations.arrivalGammaDensity 1 n x := by
    by_cases hx : 0 ≤ x
    · simp only [gammaPDF,gammaPDFReal,if_pos hx, Real.one_rpow,Real.Gamma_nat_eq_factorial,
        add_sub_cancel_right, Real.rpow_natCast, one_mul,
        LevyFoundations.arrivalGammaDensity,Set.indicator_of_mem (mem_Ici.mpr hx),
        LevyFoundations.arrivalGammaDensityReal, one_pow]
      congr 1
      ring
    · simp [gammaPDF,gammaPDFReal,hx,LevyFoundations.arrivalGammaDensity,Set.mem_Ici]
  have finiteProductRealSumCharFunPowV2
      (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (θ : ℝ) :
      charFun ((Measure.pi (fun _ : Fin n => μ)).map (fun z => ∑ i, z i)) θ =
        charFun μ θ ^ n := by
    let f (x : ℝ) := Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)
    have hf : Measurable f := by fun_prop
    have hSum : Measurable (fun z : Fin n → ℝ => ∑ i, z i) := by fun_prop
    rw [charFun_apply_real, charFun_apply_real]
    change (∫ x, f x ∂Measure.map _ _) = (∫ x, f x ∂μ) ^ n
    rw [integral_map hSum.aemeasurable hf.aestronglyMeasurable]
    have he : (fun z : Fin n → ℝ => f (∑ i, z i)) = fun z => ∏ i, f (z i) := by
      funext z
      unfold f
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [he]
    simpa using (integral_fintype_prod_eq_pow (μ := μ) (f := f) (ι := Fin n))
  obtain ⟨M,hM,hchar,_⟩ := unitExponentialObservationCharacteristicLawV2 P X Psi hX hExponent
  letI : IsProbabilityMeasure M := hM
  refine ⟨M,hM,hchar,?_⟩
  intro a _ha
  let B := {y : ℝ | |y| < a}
  have hB : MeasurableSet B := measurableSet_lt continuous_abs.measurable measurable_const
  obtain ⟨E,hE,hEa⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let Z (z : ℝ × Omega) := E ((fun t => X t z.2),z.1.toNNReal)
  have hZ : Measurable Z := hE.comp (((measurable_pi_lambda _ hX.1).comp measurable_snd).prodMk
    (measurable_real_toNNReal.comp measurable_fst))
  let F (z : ℝ × Omega) : ENNReal := (Z ⁻¹' B).indicator 1 z
  have hF : Measurable F := measurable_const.indicator (hZ hB)
  let g (t : ℝ) := ∫⁻ w, F (t,w) ∂P
  have hg : Measurable g := Measurable.lintegral_prod_right hF
  have hZX : ∀ᵐ w ∂P, ∀ t : ℝ, Z (t,w) = X t.toNNReal w :=
    hX.2.2.2.2.mono (fun w hw t => hEa _ (fun s => (hw s).1) _)
  have ht (t : ℝ) : g t = P {w | X t.toNNReal w ∈ B} := by
    change (∫⁻ w, F (t,w) ∂P) = P ((X t.toNNReal) ⁻¹' B)
    rw [← lintegral_indicator_one ((hX.1 _) hB)]
    apply lintegral_congr_ae
    filter_upwards [hZX] with w hw
    by_cases hx : X t.toNNReal w ∈ B
    · have hz : (t,w) ∈ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
      simp only [F,Set.indicator_of_mem hz,Set.indicator_of_mem (show w ∈ X t.toNNReal ⁻¹' B from hx)]
      rfl
    · have hz : (t,w) ∉ Z ⁻¹' B := by simpa only [Set.mem_preimage,hw t] using hx
      simp only [F,Set.indicator_of_notMem hz,Set.indicator_of_notMem (show w ∉ X t.toNNReal ⁻¹' B from hx)]
  have occ : (∫⁻ w, occupationTime X a w ∂P) = ∫⁻ t in Ici (0 : ℝ), g t := by
    change _ = ∫⁻ t in Ici (0:ℝ), ∫⁻ w, F (t,w) ∂P
    rw [lintegral_lintegral_swap (f := fun t w => F (t,w)) hF.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hZX] with w hw
    unfold occupationTime
    apply lintegral_congr
    intro t
    by_cases hh : |X t.toNNReal w| < a
    · have hz : (t,w) ∈ Z ⁻¹' B := by change |Z (t,w)| < a; rwa [hw t]
      simp [F,hh,hz]
    · have hz : (t,w) ∉ Z ⁻¹' B := by change ¬ |Z (t,w)| < a; rwa [hw t]
      simp [F,hh,hz]
  rw [occ, ← gammaSkeletonRewardsRecoverContinuousOccupationV2 g hg]
  apply tsum_congr
  intro n
  obtain ⟨N,hN,hnC,hnB⟩ := integerGammaObservationCharacteristicLawV2 P X Psi n hX hExponent
  letI : IsProbabilityMeasure N := hN
  let U : Measure (Fin (n+1) → ℝ) := Measure.pi (fun _ => M)
  let sumZ (z : Fin (n+1) → ℝ) : ℝ := ∑ i, z i
  have hm : Measurable sumZ := by dsimp [sumZ]; fun_prop
  have hFMe : IsProbabilityMeasure (U.map sumZ) := Measure.isProbabilityMeasure_map hm.aemeasurable
  letI : IsProbabilityMeasure (U.map sumZ) := hFMe
  have heq : N = U.map sumZ := by
    apply Measure.ext_of_charFun
    funext θ
    rw [hnC θ]
    change _ = charFun ((Measure.pi (fun _ : Fin (n+1) => M)).map (fun z => ∑ i, z i)) θ
    rw [finiteProductRealSumCharFunPowV2 M (n+1) θ,hchar θ]
  have hh := hnB B hB
  simp_rw [← ht] at hh
  rw [heq,Measure.map_apply hm hB] at hh
  change _ = U (sumZ ⁻¹' B)
  have hpm : Measurable (gammaPDF ((n:ℝ)+1) 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [hh, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hpm hg]
  rw [← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply, gammaPDFArrivalOneEqualityV1]
  by_cases hh : t ∈ Ici (0 : ℝ)
  · simp [hh]
  · simp [hh,LevyFoundations.arrivalGammaDensity]
