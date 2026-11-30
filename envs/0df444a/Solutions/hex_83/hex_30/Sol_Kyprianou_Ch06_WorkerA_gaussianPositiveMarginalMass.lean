-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.gaussianPositiveMarginalMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:07:52.417369+00:00
-- url     : https://prove2.me/submissions/155cd854-c908-46df-9599-3a438da238fa

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_4e.hex_6d.Thm_ProbabilityTheory_norm_levyCompensatedIntegrand_le
import Theorems.hex_52.hex_c8.Thm_ProbabilityTheory_levyCompensatedIntegrand_def
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The compensated jump integral is negligible under Gaussian small-time scaling. -/
theorem scaledJumpIntegral (nu : Measure ℝ)
    (hfin : (∫⁻ x : ℝ, ENNReal.ofReal (min 1 (x ^ 2)) ∂nu) < ⊤)
    (hint : ∀ q : ℝ, Integrable (levyCompensatedIntegrand q) nu)
    (q : ℝ) :
    Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) *
      ∫ x, levyCompensatedIntegrand (q * Real.sqrt ((n : ℝ) + 1)) x ∂nu)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := Real.sqrt_pos.2 (by positivity)
  have hrs (n : ℕ) : r n ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hr1 (n : ℕ) : 1 ≤ r n := by
    have h := hrs n
    nlinarith [hr n, show (0 : ℝ) ≤ n by positivity]
  have hrt : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hi : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := hrt.inv_tendsto_atTop
  let F : ℕ → ℝ → ℂ := fun n x =>
    ((1 / (r n)^2 : ℝ) : ℂ) * levyCompensatedIntegrand (q * r n) x
  have hdom : Integrable (fun x : ℝ => min 1 (x^2)) nu :=
    ⟨(by fun_prop : Measurable (fun x : ℝ => min 1 (x^2))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => by positivity))).mpr hfin⟩
  have hbound (n : ℕ) (x : ℝ) :
      ‖F n x‖ ≤ (2 + 3*q^2) * min 1 (x^2) := by
    have hn := norm_levyCompensatedIntegrand_le (q*r n) x
    have hp : 0 < r n ^ 2 := by positivity
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1 / r n ^ 2) * ((2 + 3*(q*r n)^2) * min 1 (x^2)) :=
        mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (2 / r n^2 + 3*q^2) * min 1 (x^2) := by
        field_simp [ne_of_gt (hr n)]
        <;> ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h : 2 / r n^2 ≤ 2 := (div_le_iff₀ hp).mpr (by nlinarith [hr1 n])
        linarith
  have hlinear (a x : ℝ) : ‖levyCompensatedIntegrand a x‖ ≤ 2 + |x*a| := by
    rw [levyCompensatedIntegrand_def]
    have he : ‖Complex.exp ((x : ℂ) * (a : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    have hc : ‖(x : ℂ) * (a : ℂ) * Complex.I * (if |x| < 1 then 1 else 0)‖ ≤ |x*a| := by
      split_ifs <;> simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul] <;> positivity
    calc
      _ ≤ ‖Complex.exp ((x : ℂ) * (a : ℂ) * Complex.I) - 1‖ + _ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((x : ℂ) * (a : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |x*a| :=
        add_le_add (norm_sub_le _ _) hc
      _ = _ := by rw [he, norm_one]; ring
  have hpoint (x : ℝ) : Tendsto (fun n => F n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => 2 * (r n)⁻¹ ^ 2 + |x*q| * (r n)⁻¹)
    · intro n
      dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        _ ≤ (1/r n^2) * (2 + |x*(q*r n)|) :=
          mul_le_mul_of_nonneg_left (hlinear _ _) (by positivity)
        _ = _ := by
          rw [← mul_assoc, abs_mul, abs_of_pos (hr n)]
          field_simp [ne_of_gt (hr n)]
          <;> ring
    · simpa using (hi.pow 2 |>.const_mul 2).add (hi.const_mul |x*q|)
  have hdc := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0 : ℂ)) (fun x => (2+3*q^2)*min 1 (x^2))
    (Eventually.of_forall (fun n => ((hint (q*r n)).const_mul _).aestronglyMeasurable))
    (Eventually.of_forall (fun n => Eventually.of_forall (hbound n)))
    (hdom.const_mul _) (Eventually.of_forall hpoint)
  simpa only [F, integral_const_mul, hrs, integral_zero] using hdc

/-- Gaussian scaling of the marginals yields uniformly positive right-half-line mass. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hGaussian : 0 < sigma2) :
    ∃ p : Real, 0 < p ∧ ∃ N : Nat, ∀ n ≥ N,
      p ≤ P.real {w | 0 < X (1 / ((n : NNReal) + 1)) w} := by
  let r : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ)+1)
  let t : ℕ → NNReal := fun n => 1 / ((n : NNReal)+1)
  have hr (n : ℕ) : 0 < r n := Real.sqrt_pos.2 (by positivity)
  have hrs (n : ℕ) : r n ^ 2 = (n : ℝ)+1 := Real.sq_sqrt (by positivity)
  have ht (n : ℕ) : (t n : ℝ) = 1 / ((n : ℝ)+1) := by simp [t]
  have hrt : Tendsto r atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hi : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := hrt.inv_tendsto_atTop
  let Y (n : ℕ) (w : Omega) := r n * X (t n) w
  have hY (n : ℕ) : Measurable (Y n) := measurable_const.mul (hX.1 _)
  let mu (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨P.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩
  let g : ProbabilityMeasure ℝ := ⟨gaussianReal 0 sigma2, inferInstance⟩
  have hcomp (q x : ℝ) :
      levyCompensatedIntegrand q x =
        Complex.exp (Complex.I * (↑(q*x) : ℂ)) - 1 -
          (if |x| < 1 then Complex.I * (↑(q*x) : ℂ) else 0) := by
    rw [levyCompensatedIntegrand_def]
    push_cast
    split_ifs <;> congr 1 <;> try ring <;> congr 1 <;> ring
  have hint (q : ℝ) : Integrable (levyCompensatedIntegrand q) nu := by
    rw [show levyCompensatedIntegrand q = _ from funext (hcomp q)]
    exact hTriplet.2.2.1 q
  have hweak : Tendsto mu atTop (𝓝 g) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro q
    have hcf (n : ℕ) :
        charFun (mu n : Measure ℝ) q =
          Complex.exp (Complex.I * (↑(b*q/(r n) : ℝ) : ℂ) -
            (↑((sigma2 : ℝ)*q^2/2 : ℝ) : ℂ) +
            ((1 / ((n : ℝ)+1) : ℝ) : ℂ) *
              ∫ x, levyCompensatedIntegrand (q*r n) x ∂nu) := by
      change charFun (P.map (Y n)) q = _
      rw [charFun_apply_real, integral_map (hY n).aemeasurable (by fun_prop)]
      have heq : (fun w => Complex.exp ((q : ℂ) * (Y n w : ℂ) * Complex.I)) =
          (fun w => Complex.exp (Complex.I * (↑((q*r n)*X (t n) w) : ℂ))) := by
        funext w
        dsimp [Y]
        push_cast
        congr 1
        ring
      rw [heq, hTriplet.2.2.2 (t n) (q*r n), ht]
      simp_rw [← hcomp]
      congr 1
      push_cast
      have hn : (r n : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hr n)
      have hs : (r n : ℂ)^2 = (n : ℂ)+1 := by exact_mod_cast hrs n
      rw [← hs]
      field_simp [hn]
      <;> ring_nf
      <;> field_simp
      <;> ring
    have hd : Tendsto (fun n => b*q/(r n)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hi.const_mul (b*q)
    have hdc : Tendsto (fun n => Complex.I * (↑(b*q/(r n) : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hd).const_mul Complex.I
    have hj := scaledJumpIntegral nu hTriplet.2.1 hint q
    change (Tendsto (fun n => charFun (mu n : Measure ℝ) q) atTop
      (𝓝 (charFun (gaussianReal 0 sigma2) q)))
    simp_rw [hcf, charFun_gaussianReal]
    have hlim := (hdc.sub (tendsto_const_nhds (x := (↑((sigma2 : ℝ)*q^2/2 : ℝ) : ℂ)))).add hj
    simpa [r, Function.comp_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow] using
      (Complex.continuous_exp.continuousAt.tendsto.comp hlim)
  have hmass : 0 < (gaussianReal 0 sigma2) (Ioi (0 : ℝ)) := by
    rw [gaussianReal_apply 0 (ne_of_gt hGaussian)]
    apply (lintegral_pos_iff_support (measurable_gaussianPDF 0 sigma2)).mpr
    have hs : Function.support (gaussianPDF 0 sigma2) = univ := by
      ext x
      simp [Function.mem_support, ne_of_gt (gaussianPDF_pos 0 (ne_of_gt hGaussian) x)]
    rw [hs, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioi]
    simp
  have hfinite : (gaussianReal 0 sigma2) (Ioi (0 : ℝ)) ≠ ⊤ := measure_ne_top _ _
  let p := ((gaussianReal 0 sigma2) (Ioi (0 : ℝ))).toReal / 2
  have hp : 0 < p := div_pos (ENNReal.toReal_pos (ne_of_gt hmass) hfinite) (by norm_num)
  have hp' : ENNReal.ofReal p < (gaussianReal 0 sigma2) (Ioi (0 : ℝ)) := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfinite).mp
    rw [ENNReal.toReal_ofReal hp.le]
    dsimp [p]
    linarith [ENNReal.toReal_pos (ne_of_gt hmass) hfinite]
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak
    (G := Ioi (0 : ℝ)) isOpen_Ioi
  have hev := eventually_lt_of_lt_liminf (hp'.trans_le hport)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨p,hp,N,fun n hn => ?_⟩
  have he := hN n hn
  change ENNReal.ofReal p < (P.map (Y n)) (Ioi (0 : ℝ)) at he
  rw [Measure.map_apply (hY n) measurableSet_Ioi] at he
  have hset : Y n ⁻¹' Ioi (0 : ℝ) = {w | 0 < X (t n) w} := by
    ext w
    exact mul_pos_iff_of_pos_left (hr n)
  rw [hset] at he
  have hr' := ENNReal.toReal_mono (measure_ne_top P _) he.le
  rw [ENNReal.toReal_ofReal hp.le] at hr'
  exact hr'
