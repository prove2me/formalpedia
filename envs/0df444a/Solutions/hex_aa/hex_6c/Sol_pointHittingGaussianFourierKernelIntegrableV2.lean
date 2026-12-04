-- Prove2me | solution 1 for pointHittingGaussianFourierKernelIntegrableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:34:05.042918+00:00
-- url     : https://prove2.me/submissions/37f12366-d33f-47b3-b79c-f4b0c67a5c9b

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Set ProbabilityTheory
open scoped Topology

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
    0 < sigma2 → Integrable (fun θ : ℝ => ((1 : ℂ) / (1 + Psi θ)).re) volume := by
  have sameNonnegativeExponentialRay (z w : ℂ)
      (h : ∀ t : NNReal, 
        Complex.exp (((t:ℝ):ℂ)*z) = Complex.exp (((t:ℝ):ℂ)*w)) : z = w := by
    have diff (a : ℂ) : HasDerivWithinAt (fun r : ℝ => Complex.exp ((r:ℂ)*a)) a (Ici 0) 0 := by
      have h0 : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have h1 := (h0.mul_const a).cexp
      simpa using h1.hasDerivWithinAt (s := Ici (0:ℝ))
    have hh : ∀ r : ℝ, r ∈ Ici 0 → Complex.exp ((r:ℂ)*z) = Complex.exp ((r:ℂ)*w) := by
      intro r hr
      simpa [Real.coe_toNNReal r hr] using h r.toNNReal
    have hw := (diff w).congr_of_mem hh (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    exact ((diff z).derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hw.derivWithin (uniqueDiffWithinAt_Ici 0))

  have realLevyFourierExponentMeasurableAndGaussianLowerV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (b : ℝ) (v : NNReal) (nu : Measure ℝ) (Psi : ℝ → ℂ)
      (hMeas : ∀ t, Measurable (X t))
      (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b v nu)
      (hPsi : ∀ (t : NNReal) (θ : ℝ),
        (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
          Complex.exp (-(↑(t : ℝ) : ℂ) * Psi θ)) :
      Measurable Psi ∧ ∀ θ : ℝ, (v:ℝ)*θ^2/2 ≤ (Psi θ).re := by
    let J (θ x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
      (if |x| < 1 then Complex.I * (↑(θ*x):ℂ) else 0)
    let F (θ : ℝ) : ℂ := Complex.I * (↑(b*θ):ℂ) -
      (↑(((v:ℝ)*θ^2/2):ℝ):ℂ) + ∫ x, J θ x ∂nu
    have hEq (θ : ℝ) : F θ = -Psi θ := by
      apply sameNonnegativeExponentialRay
      intro t
      have hh := (hT.2.2.2 t θ).symm.trans (hPsi t θ)
      simpa only [F,J,pow_zero,one_mul,neg_mul,mul_neg] using hh
    constructor
    · let r (n : ℕ) : ℝ := (((n:ℝ)+1))⁻¹
      have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
      have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
        refine tendsto_atTop.2 fun a => ?_
        obtain ⟨N,hN⟩ := exists_nat_ge a
        filter_upwards [eventually_ge_atTop N] with n hn
        exact hN.trans (by exact_mod_cast (show N ≤ n+1 by omega))
      have hr0 : Tendsto r atTop (𝓝[≠] (0:ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp htop,
          Eventually.of_forall fun n => (hr n).ne'⟩
      let A (n : ℕ) (θ : ℝ) : ℂ :=
        -(r n)⁻¹ • (Complex.exp ((r n:ℂ)*(-Psi θ))-1)
      have hm (n : ℕ) : Measurable (A n) := by
        let t := (r n).toNNReal
        have hEq (θ : ℝ) : Complex.exp ((r n:ℂ)*(-Psi θ)) = charFun (P.map (X t)) θ := by
          rw [charFun_apply_real, integral_map (hMeas t).aemeasurable (by fun_prop)]
          have h := hPsi t θ
          have hInt :
              (∫ w, Complex.exp ((θ:ℂ) * (X t w:ℂ) * Complex.I) ∂P) =
              ∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro w
            push_cast
            ring_nf
          rw [hInt,h]
          simp [t,Real.coe_toNNReal _ (hr n).le,mul_neg,neg_mul]
        change Measurable (fun θ : ℝ => -(r n)⁻¹ • (Complex.exp ((r n:ℂ)*(-Psi θ))-1))
        have hc : Continuous (fun θ => Complex.exp ((r n:ℂ)*(-Psi θ))) := by
          rw [funext hEq]
          exact continuous_charFun
        have hp : Measurable (fun θ : ℝ => (↑(-(r n)⁻¹) : ℂ) *
            (Complex.exp ((r n:ℂ)*(-Psi θ))-1)) := measurable_const.mul (hc.measurable.sub measurable_const)
        simpa only [Complex.real_smul] using hp
      apply measurable_of_tendsto_metrizable hm
      apply tendsto_pi_nhds.2
      intro θ
      have h0 : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      have hd : HasDerivAt (fun r : ℝ => Complex.exp ((r:ℂ)*(-Psi θ))) (-Psi θ) 0 := by
        simpa using (h0.mul_const (-Psi θ)).cexp
      have h := hd.tendsto_slope_zero.comp hr0
      simpa [A,neg_smul] using h.neg
    · intro θ
      have h0 (x : ℝ) : (J θ x).re ≤ 0 := by
        have he : (J θ x).re = Real.cos (θ*x) - 1 := by
          dsimp only [J]
          by_cases hx : |x| < 1 <;>
            simp [hx,Complex.mul_re,Complex.mul_im,Complex.exp_re]
        rw [he]
        linarith [Real.cos_le_one (θ*x)]
      have hi : (∫ x, J θ x ∂nu).re ≤ 0 := by
        have hh := integral_re (show Integrable (J θ) nu from hT.2.2.1 θ)
        change (∫ x, (J θ x).re ∂nu) = (∫ x, J θ x ∂nu).re at hh
        rw [← hh]
        exact integral_nonpos h0
      have hh := congrArg Complex.re (hEq θ)
      simp only [F,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,mul_zero,zero_mul,sub_zero] at hh
      linarith

  have resolventFourierKernelBoundOfPositiveRealPartV1 (z : ℂ) (h : 0 ≤ z.re) :
      0 ≤ ((1:ℂ)/(1+z)).re ∧ ((1:ℂ)/(1+z)).re ≤ (1+z.re)⁻¹ := by
    have ha : 0 < 1+z.re := by linarith
    have hh : 0 < Complex.normSq (1+z) := by
      rw [Complex.normSq_apply,Complex.add_re,Complex.one_re]
      nlinarith [mul_pos ha ha, mul_self_nonneg (1+z).im]
    rw [one_div,Complex.inv_re,Complex.add_re,Complex.one_re]
    refine ⟨div_nonneg ha.le hh.le,?_⟩
    rw [← one_div]
    apply (div_le_div_iff₀ hh ha).2
    simp only [one_mul,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
      Complex.one_im,zero_add]
    nlinarith [sq_nonneg z.im]

  have pointHittingFourierIntegrableOfGaussianV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (b : ℝ) (v : NNReal) (nu : Measure ℝ) (Psi : ℝ → ℂ)
      (hMeas : ∀ t, Measurable (X t))
      (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b v nu)
      (hPsi : ∀ (t : NNReal) (θ : ℝ),
        (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
          Complex.exp (-(↑(t : ℝ) : ℂ) * Psi θ))
      (hV : 0 < v) :
      Integrable (fun θ : ℝ => ((1 : ℂ)/(1+Psi θ)).re) volume := by
    obtain ⟨hc,hp⟩ := realLevyFourierExponentMeasurableAndGaussianLowerV1 P X b v nu Psi hMeas hT hPsi
    let c : ℝ := min 1 ((v:ℝ)/2)
    have hv : 0 < (v:ℝ) := by exact_mod_cast hV
    have h0 : 0<c := lt_min (by norm_num) (by positivity)
    have h1 : c ≤ 1 := min_le_left ..
    have h2 : c ≤ (v:ℝ)/2 := min_le_right ..
    apply (integrable_inv_one_add_sq.const_mul c⁻¹).mono'
      (show AEStronglyMeasurable (fun θ : ℝ => ((1:ℂ)/(1+Psi θ)).re) volume from by
        refine StronglyMeasurable.aestronglyMeasurable (Measurable.stronglyMeasurable ?_)
        exact Complex.continuous_re.measurable.comp (measurable_const.div (measurable_const.add hc)))
    filter_upwards [] with θ
    have hh := hp θ
    have hr : 0 ≤ (Psi θ).re := (by positivity : 0 ≤ (v:ℝ)*θ^2/2).trans hh
    obtain ⟨ha,hk⟩ := resolventFourierKernelBoundOfPositiveRealPartV1 (Psi θ) hr
    rw [Real.norm_eq_abs,abs_of_nonneg ha]
    refine hk.trans ?_
    rw [← mul_inv]
    apply inv_le_inv₀ (by positivity) (by positivity) |>.2
    have q := mul_le_mul_of_nonneg_right h2 (sq_nonneg θ)
    nlinarith
  intro hG
  exact pointHittingFourierIntegrableOfGaussianV1 P X b sigma2 Pi Psi hX.1 hTriplet hPsi hG
