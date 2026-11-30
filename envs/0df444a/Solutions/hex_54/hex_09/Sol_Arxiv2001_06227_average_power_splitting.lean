-- Prove2me | solution 1 for Arxiv2001_06227.average_power_splitting
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T01:16:18.616856+00:00
-- url     : https://prove2.me/submissions/68473152-6f49-4ef9-b351-ce39c1068c2d

import Mathlib
import Definitions.hex_d2.hex_b4.Def_Arxiv2001_06227_Basic

open MeasureTheory Filter Topology

namespace Arxiv2001_06227

lemma clm_decomp (L : Space →L[ℝ] ℂ) :
    L = ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight
      (L (EuclideanSpace.single i 1)) := by
  ext v
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v]
  simp [map_sum, map_smul]

lemma pd_eq_lim (f : Space → ℂ) (hf : Differentiable ℝ f) (i : Fin 3) (y : Space) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (f (y + (1 / ((n : ℝ) + 1)) •
      EuclideanSpace.single i 1) - f y)) atTop (𝓝 (pd f i y)) := by
  set e : Space := EuclideanSpace.single i 1
  have h1 : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have hd : HasDerivAt (fun t : ℝ => f (y + t • e)) (pd f i y) 0 := by
    have := (hf (y + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    simpa [pd, e, Function.comp_def] using this
  have hs := hd.tendsto_slope_zero
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  have := hs.comp hu
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp [Function.comp]

lemma balance_alg (eps0 mu0 c omega : ℝ) (heps0 : 0 < eps0)
    (hc : 0 < c) (homega : 0 < omega) (hvac : mu0 * eps0 * c ^ 2 = 1) (E0v a L D : ℂ)
    (h : L + (((omega / c) ^ 2 : ℝ) : ℂ) * a = -((((omega / c) ^ 2 : ℝ) : ℂ) * D)) :
    (1 / 2 : ℝ) * ((-(Complex.I * (omega : ℂ) * (eps0 : ℂ) * D)) * (starRingEnd ℂ) E0v).re =
      (1 / 2 : ℝ) * ((-(Complex.I * (omega : ℂ) * (eps0 : ℂ) * D)) *
        (starRingEnd ℂ) (E0v + a)).re +
      (1 / (2 * mu0 * omega)) * ((starRingEnd ℂ) a * L).im := by
  have hk : (0 : ℝ) < (omega / c) ^ 2 := by positivity
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im] at h1 h2
  have hDr : D.re = -(L.re + (omega / c) ^ 2 * a.re) / (omega / c) ^ 2 := by
    rw [eq_div_iff hk.ne']; linarith
  have hDi : D.im = -(L.im + (omega / c) ^ 2 * a.im) / (omega / c) ^ 2 := by
    rw [eq_div_iff hk.ne']; linarith
  have hmu : mu0 = 1 / (eps0 * c ^ 2) := by field_simp; linarith
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, map_add]
  rw [hDr, hDi, hmu]
  field_simp
  ring

lemma sca_formula (mu0 omega : ℝ) (F : Space → ℂ) (x : Space) (h1 : DifferentiableAt ℝ F x)
    (h2 : ∀ i, DifferentiableAt ℝ (pd F i) x) :
    scaPower mu0 omega F x =
      (1 / (2 * mu0 * omega)) * ((starRingEnd ℂ) (F x) * lap F x).im := by
  have key : ∀ i, pd (fun y => energyCurrent mu0 omega F y i) i x =
      (1 / (2 * mu0 * omega)) * ((starRingEnd ℂ) (F x) * pd (pd F i) i x).im := by
    intro i
    have hc : HasFDerivAt (fun y => (starRingEnd ℂ) (F y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F x)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x h1.hasFDerivAt
    have hm := hc.mul (h2 i).hasFDerivAt
    have him := (Complex.imCLM.hasFDerivAt.comp x hm).const_mul (1 / (2 * mu0 * omega))
    have him' : HasFDerivAt (fun y => (1 / (2 * mu0 * omega)) *
        ((starRingEnd ℂ) (F y) * pd F i y).im) _ x := him
    show (fderiv ℝ (fun y => energyCurrent mu0 omega F y i) x) (EuclideanSpace.single i 1) = _
    simp only [energyCurrent]
    rw [him'.fderiv]
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im, pd]
    ring_nf
    simp
  unfold scaPower div3 lap
  simp only [key, Finset.mul_sum, Complex.im_sum]

lemma pd_norm_le (F : Space → ℂ) (i : Fin 3) (y : Space) : ‖pd F i y‖ ≤ ‖fderiv ℝ F y‖ := by
  unfold pd
  calc _ ≤ ‖fderiv ℝ F y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Space)‖ :=
        (fderiv ℝ F y).le_opNorm _
    _ = _ := by simp

lemma c2_pd (F : Space → ℂ) (hF : ContDiff ℝ 2 F) (i : Fin 3) :
    Differentiable ℝ (pd F i) ∧
      ∀ y, ‖fderiv ℝ (pd F i) y‖ ≤ ‖fderiv ℝ (fderiv ℝ F) y‖ := by
  have hd2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set e : Space := EuclideanSpace.single i 1
  have hh : ∀ y, HasFDerivAt (pd F i)
      ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ F) y)) y := fun y =>
    (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp y (hd2 y).hasFDerivAt
  refine ⟨fun y => (hh y).differentiableAt, fun y => ?_⟩
  rw [(hh y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  calc ‖(fderiv ℝ (fderiv ℝ F) y v) e‖ ≤ ‖fderiv ℝ (fderiv ℝ F) y v‖ * ‖e‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ F) y‖ * ‖v‖ * ‖e‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp [e]

lemma cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (u v : Ω → ℂ) (hu : Integrable u P) (hv : Integrable v P)
    (huv : Integrable (fun ξ => u ξ * (starRingEnd ℂ) (v ξ)) P) :
    ∫ ξ, (u ξ - ∫ ζ, u ζ ∂P) * (starRingEnd ℂ) (v ξ - ∫ ζ, v ζ ∂P) ∂P =
      (∫ ξ, u ξ * (starRingEnd ℂ) (v ξ) ∂P) -
        (∫ ζ, u ζ ∂P) * (starRingEnd ℂ) (∫ ζ, v ζ ∂P) := by
  set U := ∫ ζ, u ζ ∂P
  set V := ∫ ζ, v ζ ∂P
  have e : (fun ξ => (u ξ - U) * (starRingEnd ℂ) (v ξ - V)) = fun ξ =>
      (u ξ * (starRingEnd ℂ) (v ξ) - u ξ * (starRingEnd ℂ) V) -
        (U * (starRingEnd ℂ) (v ξ) - U * (starRingEnd ℂ) V) := by
    funext ξ; simp only [map_sub]; ring
  have hcv : Integrable (fun ξ => (starRingEnd ℂ) (v ξ)) P :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hv
  have i1 : Integrable (fun ξ => u ξ * (starRingEnd ℂ) V) P := hu.mul_const _
  have i2 : Integrable (fun ξ => U * (starRingEnd ℂ) (v ξ)) P := hcv.const_mul _
  have i3 : Integrable (fun _ : Ω => U * (starRingEnd ℂ) V) P := integrable_const _
  have i4 : Integrable (fun ξ => u ξ * (starRingEnd ℂ) (v ξ) - u ξ * (starRingEnd ℂ) V) P :=
    huv.sub i1
  have i5 : Integrable (fun ξ => U * (starRingEnd ℂ) (v ξ) - U * (starRingEnd ℂ) V) P :=
    i2.sub i3
  rw [e, integral_sub i4 i5, integral_sub huv i1, integral_sub i2 i3,
    integral_mul_const, integral_const_mul, integral_conj]
  simp [U, V]

lemma pd_sub (f g : Space → ℂ) (i : Fin 3) (x : Space) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd (fun y => f y - g y) i x = pd f i x - pd g i x := by
  unfold pd
  rw [fderiv_fun_sub hf hg]
  rfl

section Bdd

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An a.e.-strongly measurable, uniformly bounded random variable. -/
def Bdd (P : Measure Ω) (g : Ω → ℂ) : Prop :=
  AEStronglyMeasurable g P ∧ ∃ M, ∀ ξ, ‖g ξ‖ ≤ M

lemma Bdd.const (z : ℂ) : Bdd P (fun _ => z) := ⟨aestronglyMeasurable_const, ‖z‖, fun _ => le_rfl⟩

lemma Bdd.mul {g h : Ω → ℂ} (hg : Bdd P g) (hh : Bdd P h) : Bdd P (fun ξ => g ξ * h ξ) := by
  obtain ⟨M, hM⟩ := hg.2
  obtain ⟨N, hN⟩ := hh.2
  exact ⟨hg.1.mul hh.1, M * N, fun ξ => by
    rw [norm_mul]; exact mul_le_mul (hM ξ) (hN ξ) (norm_nonneg _) ((norm_nonneg _).trans (hM ξ))⟩

lemma Bdd.add {g h : Ω → ℂ} (hg : Bdd P g) (hh : Bdd P h) : Bdd P (fun ξ => g ξ + h ξ) := by
  obtain ⟨M, hM⟩ := hg.2
  obtain ⟨N, hN⟩ := hh.2
  exact ⟨hg.1.add hh.1, M + N, fun ξ => (norm_add_le _ _).trans (add_le_add (hM ξ) (hN ξ))⟩

lemma Bdd.neg {g : Ω → ℂ} (hg : Bdd P g) : Bdd P (fun ξ => -g ξ) := by
  obtain ⟨M, hM⟩ := hg.2
  exact ⟨hg.1.neg, M, fun ξ => by rw [norm_neg]; exact hM ξ⟩

lemma Bdd.conj {g : Ω → ℂ} (hg : Bdd P g) : Bdd P (fun ξ => (starRingEnd ℂ) (g ξ)) := by
  obtain ⟨M, hM⟩ := hg.2
  exact ⟨Complex.continuous_conj.comp_aestronglyMeasurable hg.1, M, fun ξ => by
    rw [Complex.norm_conj]; exact hM ξ⟩

lemma Bdd.integrable [IsFiniteMeasure P] {g : Ω → ℂ} (hg : Bdd P g) : Integrable g P := by
  obtain ⟨M, hM⟩ := hg.2
  exact Integrable.of_bound hg.1 M (ae_of_all _ hM)

lemma int_re {g : Ω → ℂ} (hg : Integrable g P) : ∫ ξ, (g ξ).re ∂P = (∫ ξ, g ξ ∂P).re := by
  simpa using Complex.reCLM.integral_comp_comm hg

lemma int_im {g : Ω → ℂ} (hg : Integrable g P) : ∫ ξ, (g ξ).im ∂P = (∫ ξ, g ξ ∂P).im := by
  simpa using Complex.imCLM.integral_comp_comm hg

variable [IsProbabilityMeasure P]

lemma split_re (u v : Ω → ℂ) (bu : Bdd P u) (bv : Bdd P v) (r : ℝ) :
    ∫ ξ, r * (u ξ * (starRingEnd ℂ) (v ξ)).re ∂P =
      r * ((∫ ξ, u ξ ∂P) * (starRingEnd ℂ) (∫ ξ, v ξ ∂P)).re +
        ∫ ξ, r * ((u ξ - ∫ ζ, u ζ ∂P) * (starRingEnd ℂ) (v ξ - ∫ ζ, v ζ ∂P)).re ∂P := by
  have huv := (bu.mul bv.conj).integrable
  have hc := cov u v bu.integrable bv.integrable huv
  have hi : Integrable (fun ξ => (u ξ - ∫ ζ, u ζ ∂P) * (starRingEnd ℂ) (v ξ - ∫ ζ, v ζ ∂P)) P :=
    ((bu.add (Bdd.const (-∫ ζ, u ζ ∂P))).mul (bv.add (Bdd.const (-∫ ζ, v ζ ∂P))).conj).integrable.congr
      (ae_of_all _ fun ξ => by simp [sub_eq_add_neg])
  rw [integral_const_mul, integral_const_mul, int_re huv, int_re hi, hc, Complex.sub_re]
  ring

lemma split_im (u v : Ω → ℂ) (bu : Bdd P u) (bv : Bdd P v) (r : ℝ) :
    ∫ ξ, r * ((starRingEnd ℂ) (v ξ) * u ξ).im ∂P =
      r * ((starRingEnd ℂ) (∫ ξ, v ξ ∂P) * (∫ ξ, u ξ ∂P)).im +
        ∫ ξ, r * ((starRingEnd ℂ) (v ξ - ∫ ζ, v ζ ∂P) * (u ξ - ∫ ζ, u ζ ∂P)).im ∂P := by
  have huv := (bu.mul bv.conj).integrable
  have hc := cov u v bu.integrable bv.integrable huv
  have hi : Integrable (fun ξ => (u ξ - ∫ ζ, u ζ ∂P) * (starRingEnd ℂ) (v ξ - ∫ ζ, v ζ ∂P)) P :=
    ((bu.add (Bdd.const (-∫ ζ, u ζ ∂P))).mul (bv.add (Bdd.const (-∫ ζ, v ζ ∂P))).conj).integrable.congr
      (ae_of_all _ fun ξ => by simp [sub_eq_add_neg])
  simp only [mul_comm ((starRingEnd ℂ) _) _]
  rw [integral_const_mul, integral_const_mul, int_im huv, int_im hi, hc, Complex.sub_im]
  ring

end Bdd

section Avg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma meas_pd (f : Ω → Space → ℂ) (hm : ∀ y, AEStronglyMeasurable (fun ξ => f ξ y) P)
    (hd : ∀ ξ, Differentiable ℝ (f ξ)) (i : Fin 3) (y : Space) :
    AEStronglyMeasurable (fun ξ => pd (f ξ) i y) P :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) ξ => ((n : ℝ) + 1) • (f ξ (y + (1 / ((n : ℝ) + 1)) •
      EuclideanSpace.single i 1) - f ξ y))
    (fun n => AEStronglyMeasurable.fun_const_smul (f := fun ξ => f ξ (y + (1 / ((n : ℝ) + 1)) •
      EuclideanSpace.single i 1) - f ξ y) ((hm _).sub (hm y)) _)
    (ae_of_all _ fun ξ => pd_eq_lim _ (hd ξ) i y)

lemma meas_fderiv (f : Ω → Space → ℂ) (hm : ∀ y, AEStronglyMeasurable (fun ξ => f ξ y) P)
    (hd : ∀ ξ, Differentiable ℝ (f ξ)) (y : Space) :
    AEStronglyMeasurable (fun ξ => fderiv ℝ (f ξ) y) P := by
  have : (fun ξ => fderiv ℝ (f ξ) y) = fun ξ => ∑ i : Fin 3,
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (pd (f ξ) i y) :=
    funext fun ξ => clm_decomp _
  rw [this]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ Space ℂ
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
    (meas_pd f hm hd i y)

variable [IsProbabilityMeasure P]

lemma hasFDerivAt_avg (f : Ω → Space → ℂ) (hm : ∀ y, AEStronglyMeasurable (fun ξ => f ξ y) P)
    (hd : ∀ ξ, Differentiable ℝ (f ξ)) (C : ℝ) (h1 : ∀ ξ y, ‖f ξ y‖ ≤ C)
    (h2 : ∀ ξ y, ‖fderiv ℝ (f ξ) y‖ ≤ C) (x : Space) :
    HasFDerivAt (fun y => ∫ ξ, f ξ y ∂P) (∫ ξ, fderiv ℝ (f ξ) x ∂P) x :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C) Filter.univ_mem
    (Eventually.of_forall fun y => hm y)
    (Integrable.of_bound (hm x) C (ae_of_all _ fun ξ => h1 ξ x))
    (meas_fderiv f hm hd x) (ae_of_all _ fun ξ y _ => h2 ξ y) (integrable_const C)
    (ae_of_all _ fun ξ y _ => (hd ξ y).hasFDerivAt)

lemma pd_avg (f : Ω → Space → ℂ) (hm : ∀ y, AEStronglyMeasurable (fun ξ => f ξ y) P)
    (hd : ∀ ξ, Differentiable ℝ (f ξ)) (C : ℝ) (h1 : ∀ ξ y, ‖f ξ y‖ ≤ C)
    (h2 : ∀ ξ y, ‖fderiv ℝ (f ξ) y‖ ≤ C) (i : Fin 3) (x : Space) :
    pd (fun y => ∫ ξ, f ξ y ∂P) i x = ∫ ξ, pd (f ξ) i x ∂P := by
  unfold pd
  rw [(hasFDerivAt_avg f hm hd C h1 h2 x).fderiv, ContinuousLinearMap.integral_apply
    (Integrable.of_bound (meas_fderiv f hm hd x) C (ae_of_all _ fun ξ => h2 ξ x))]

end Avg

theorem main {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (eps0 mu0 c omega : ℝ) (heps0 : 0 < eps0) (_hmu0 : 0 < mu0)
    (hc : 0 < c) (homega : 0 < omega) (hvac : mu0 * eps0 * c ^ 2 = 1)
    (deps : Ω → Space → ℂ) (E0 : Space → ℂ) (Es : Ω → Space → ℂ)
    (hmeas : ∀ x, AEStronglyMeasurable (fun ξ => deps ξ x) P ∧
      AEStronglyMeasurable (fun ξ => Es ξ x) P)
    (hsmooth : ∀ ξ, ContDiff ℝ 2 (Es ξ))
    (hbound : ∃ C : ℝ, ∀ ξ x, ‖deps ξ x‖ ≤ C ∧ ‖Es ξ x‖ ≤ C ∧ ‖fderiv ℝ (Es ξ) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (Es ξ)) x‖ ≤ C)
    (hsca : ∀ ξ, IsScatteredField c omega (deps ξ) E0 (Es ξ))
    (_heff : ∃ epsEff : Space → ℂ, IsScatteredField c omega epsEff E0 (ensAvg P Es)) (x : Space) :
    meanExtPower P eps0 omega deps E0 Es x = barExtPower P eps0 omega deps E0 Es x ∧
    meanAbsPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + tildeAbsPower P eps0 omega deps E0 Es x ∧
    meanScaPower P mu0 omega Es x = barScaPower P mu0 omega Es x + tildeScaPower P mu0 omega Es x ∧
    barExtPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + tildeAbsPower P eps0 omega deps E0 Es x +
        barScaPower P mu0 omega Es x + tildeScaPower P mu0 omega Es x ∧
    barExtPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + barScaPower P mu0 omega Es x ∧
    tildeAbsPower P eps0 omega deps E0 Es x + tildeScaPower P mu0 omega Es x = 0 ∧
    meanAbsPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x - tildeScaPower P mu0 omega Es x := by
  obtain ⟨C, hC⟩ := hbound
  have hd1 : ∀ ξ, Differentiable ℝ (Es ξ) := fun ξ => (hsmooth ξ).differentiable (by norm_num)
  have hd2 : ∀ ξ i, Differentiable ℝ (pd (Es ξ) i) := fun ξ i => (c2_pd _ (hsmooth ξ) i).1
  have b0 : ∀ ξ y, ‖Es ξ y‖ ≤ C := fun ξ y => (hC ξ y).2.1
  have b1 : ∀ ξ y, ‖fderiv ℝ (Es ξ) y‖ ≤ C := fun ξ y => (hC ξ y).2.2.1
  have bp : ∀ ξ i y, ‖pd (Es ξ) i y‖ ≤ C := fun ξ i y => (pd_norm_le _ i y).trans (b1 ξ y)
  have bp' : ∀ ξ i y, ‖fderiv ℝ (pd (Es ξ) i) y‖ ≤ C := fun ξ i y =>
    ((c2_pd _ (hsmooth ξ) i).2 y).trans (hC ξ y).2.2.2
  have bpp : ∀ ξ i, ‖pd (pd (Es ξ) i) i x‖ ≤ C := fun ξ i => (pd_norm_le _ i x).trans (bp' ξ i x)
  have mEs : ∀ y, AEStronglyMeasurable (fun ξ => Es ξ y) P := fun y => (hmeas y).2
  have mpd : ∀ i y, AEStronglyMeasurable (fun ξ => pd (Es ξ) i y) P := fun i y =>
    meas_pd Es mEs hd1 i y
  have mpp : ∀ i, AEStronglyMeasurable (fun ξ => pd (pd (Es ξ) i) i x) P := fun i =>
    meas_pd (fun ξ => pd (Es ξ) i) (mpd i) (fun ξ => hd2 ξ i) i x
  -- the average field and its derivatives
  have hA_diff : ∀ y, HasFDerivAt (ensAvg P Es) (∫ ξ, fderiv ℝ (Es ξ) y ∂P) y := fun y =>
    hasFDerivAt_avg Es mEs hd1 C b0 b1 y
  have hA_pd : ∀ i, pd (ensAvg P Es) i = fun y => ∫ ξ, pd (Es ξ) i y ∂P := fun i =>
    funext fun y => pd_avg Es mEs hd1 C b0 b1 i y
  have hA_pdd : ∀ i, DifferentiableAt ℝ (pd (ensAvg P Es) i) x := fun i => by
    rw [hA_pd]
    exact (hasFDerivAt_avg (fun ξ => pd (Es ξ) i) (mpd i) (fun ξ => hd2 ξ i) C
      (fun ξ y => bp ξ i y) (fun ξ y => bp' ξ i y) x).differentiableAt
  have hA_pp : ∀ i, pd (pd (ensAvg P Es) i) i x = ∫ ξ, pd (pd (Es ξ) i) i x ∂P := fun i => by
    rw [hA_pd]
    exact pd_avg (fun ξ => pd (Es ξ) i) (mpd i) (fun ξ => hd2 ξ i) C
      (fun ξ y => bp ξ i y) (fun ξ y => bp' ξ i y) i x
  have bL : Bdd P (fun ξ => lap (Es ξ) x) := by
    refine ⟨Finset.aestronglyMeasurable_fun_sum _ fun i _ => mpp i, 3 * C, fun ξ => ?_⟩
    unfold lap
    calc ‖∑ i, pd (pd (Es ξ) i) i x‖ ≤ ∑ i : Fin 3, ‖pd (pd (Es ξ) i) i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, C := Finset.sum_le_sum fun i _ => bpp ξ i
      _ = 3 * C := by simp
  have hA_lap : lap (ensAvg P Es) x = ∫ ξ, lap (Es ξ) x ∂P := by
    unfold lap
    rw [integral_finsetSum _ (fun i _ => Integrable.of_bound (mpp i) C
      (ae_of_all _ fun ξ => bpp ξ i))]
    exact Finset.sum_congr rfl fun i _ => hA_pp i
  -- the fluctuation
  have hF_pd : ∀ ξ i, pd (fluct P Es ξ) i = fun y => pd (Es ξ) i y - pd (ensAvg P Es) i y :=
    fun ξ i => funext fun y => pd_sub _ _ i y (hd1 ξ y) (hA_diff y).differentiableAt
  have hF_diff : ∀ ξ, DifferentiableAt ℝ (fluct P Es ξ) x := fun ξ =>
    (hd1 ξ x).sub (hA_diff x).differentiableAt
  have hF_pdd : ∀ ξ i, DifferentiableAt ℝ (pd (fluct P Es ξ) i) x := fun ξ i => by
    rw [hF_pd]; exact (hd2 ξ i x).sub (hA_pdd i)
  have hF_lap : ∀ ξ, lap (fluct P Es ξ) x = lap (Es ξ) x - lap (ensAvg P Es) x := fun ξ => by
    unfold lap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF_pd]
    exact pd_sub _ _ i x (hd2 ξ i x) (hA_pdd i)
  -- scattered powers
  have hsE : ∀ ξ, scaPower mu0 omega (Es ξ) x =
      (1 / (2 * mu0 * omega)) * ((starRingEnd ℂ) (Es ξ x) * lap (Es ξ) x).im := fun ξ =>
    sca_formula _ _ _ _ (hd1 ξ x) (fun i => hd2 ξ i x)
  have hsA : barScaPower P mu0 omega Es x = (1 / (2 * mu0 * omega)) *
      ((starRingEnd ℂ) (ensAvg P Es x) * lap (ensAvg P Es) x).im :=
    sca_formula _ _ _ _ (hA_diff x).differentiableAt hA_pdd
  have hsF : ∀ ξ, scaPower mu0 omega (fluct P Es ξ) x = (1 / (2 * mu0 * omega)) *
      ((starRingEnd ℂ) (Es ξ x - ensAvg P Es x) *
        (lap (Es ξ) x - lap (ensAvg P Es) x)).im := fun ξ => by
    rw [sca_formula _ _ _ _ (hF_diff ξ) (hF_pdd ξ), hF_lap]; rfl
  -- bounded random variables
  have bEs : Bdd P (fun ξ => Es ξ x) := ⟨mEs x, C, fun ξ => b0 ξ x⟩
  have bdeps : Bdd P (fun ξ => deps ξ x) := ⟨(hmeas x).1, C, fun ξ => (hC ξ x).1⟩
  have bEt : Bdd P (fun ξ => totField E0 Es ξ x) := (Bdd.const (E0 x)).add bEs
  have bD : Bdd P (fun ξ => deps ξ x * (E0 x + Es ξ x)) := bdeps.mul bEt
  have bj : Bdd P (fun ξ => randCurrent eps0 omega deps E0 Es ξ x) :=
    (((Bdd.const (Complex.I * (omega : ℂ) * (eps0 : ℂ))).mul bdeps).mul bEt).neg
  have hEbar : ∫ ξ, totField E0 Es ξ x ∂P = E0 x + ensAvg P Es x := by
    simp only [totField]
    rw [integral_add (integrable_const _) bEs.integrable]
    simp [ensAvg]
  -- (1)
  have c1 : meanExtPower P eps0 omega deps E0 Es x = barExtPower P eps0 omega deps E0 Es x := by
    unfold meanExtPower barExtPower extPower ensAvg
    rw [integral_const_mul, int_re (bj.mul (Bdd.const _)).integrable, integral_mul_const]
  -- (2)
  have c2 : meanAbsPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + tildeAbsPower P eps0 omega deps E0 Es x :=
    split_re _ _ bj bEt (1 / 2)
  -- (3)
  have c3 : meanScaPower P mu0 omega Es x =
      barScaPower P mu0 omega Es x + tildeScaPower P mu0 omega Es x := by
    unfold meanScaPower tildeScaPower
    simp only [hsE, hsF]
    rw [hsA, hA_lap]
    exact split_im _ _ bL bEs _
  -- per-realization balance, averaged
  have hH : ∀ ξ, lap (Es ξ) x + (((omega / c) ^ 2 : ℝ) : ℂ) * Es ξ x =
      -((((omega / c) ^ 2 : ℝ) : ℂ) * (deps ξ x * (E0 x + Es ξ x))) := fun ξ => by
    rw [hsca ξ x]; ring
  have hb : ∀ ξ, extPower (randCurrent eps0 omega deps E0 Es ξ) E0 x =
      absPower (randCurrent eps0 omega deps E0 Es ξ) (totField E0 Es ξ) x +
        scaPower mu0 omega (Es ξ) x := fun ξ => by
    have := balance_alg eps0 mu0 c omega heps0 hc homega hvac (E0 x) (Es ξ x) (lap (Es ξ) x)
      _ (hH ξ)
    rw [hsE]
    simp only [extPower, absPower, randCurrent, inducedCurrent, totField, ← mul_assoc] at this ⊢
    exact this
  have hmb : meanExtPower P eps0 omega deps E0 Es x =
      meanAbsPower P eps0 omega deps E0 Es x + meanScaPower P mu0 omega Es x := by
    have iA : Integrable (fun ξ => absPower (randCurrent eps0 omega deps E0 Es ξ)
        (totField E0 Es ξ) x) P :=
      ((bj.mul bEt.conj).integrable.re).const_mul _
    have iS : Integrable (fun ξ => scaPower mu0 omega (Es ξ) x) P := by
      simp only [hsE]
      exact ((bEs.conj.mul bL).integrable.im).const_mul _
    unfold meanExtPower meanAbsPower meanScaPower
    rw [← integral_add iA iS]
    exact integral_congr_ae (ae_of_all _ hb)
  -- (5)
  have c5 : barExtPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + barScaPower P mu0 omega Es x := by
    have hint := integral_congr_ae (μ := P) (ae_of_all _ hH)
    rw [integral_add bL.integrable (bEs.integrable.const_mul _), integral_neg,
      integral_const_mul, integral_const_mul] at hint
    have bal := balance_alg eps0 mu0 c omega heps0 hc homega hvac (E0 x) (ensAvg P Es x)
      (lap (ensAvg P Es) x) _ (by rw [hA_lap]; exact hint)
    have hJ : ∫ ξ, randCurrent eps0 omega deps E0 Es ξ x ∂P =
        -(Complex.I * (omega : ℂ) * (eps0 : ℂ) * ∫ ξ, deps ξ x * (E0 x + Es ξ x) ∂P) := by
      rw [← integral_const_mul, ← integral_neg]
      congr 1; funext ξ
      simp only [randCurrent, inducedCurrent, totField]; ring
    rw [hsA]
    unfold barExtPower barAbsPower extPower absPower
    rw [show ensAvg P (randCurrent eps0 omega deps E0 Es) x =
      ∫ ξ, randCurrent eps0 omega deps E0 Es ξ x ∂P from rfl, hJ,
      show ensAvg P (totField E0 Es) x = ∫ ξ, totField E0 Es ξ x ∂P from rfl, hEbar]
    exact bal
  have c4 : barExtPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + tildeAbsPower P eps0 omega deps E0 Es x +
        barScaPower P mu0 omega Es x + tildeScaPower P mu0 omega Es x := by
    linarith
  refine ⟨c1, c2, c3, c4, c5, by linarith, by linarith⟩

end Arxiv2001_06227

open Arxiv2001_06227 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (eps0 mu0 c omega : ℝ) (heps0 : 0 < eps0) (hmu0 : 0 < mu0)
    (hc : 0 < c) (homega : 0 < omega) (hvac : mu0 * eps0 * c ^ 2 = 1)
    (deps : Ω → Space → ℂ) (E0 : Space → ℂ) (Es : Ω → Space → ℂ)
    (hmeas : ∀ x, AEStronglyMeasurable (fun ξ => deps ξ x) P ∧
      AEStronglyMeasurable (fun ξ => Es ξ x) P)
    (hsmooth : ∀ ξ, ContDiff ℝ 2 (Es ξ))
    (hbound : ∃ C : ℝ, ∀ ξ x, ‖deps ξ x‖ ≤ C ∧ ‖Es ξ x‖ ≤ C ∧ ‖fderiv ℝ (Es ξ) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (Es ξ)) x‖ ≤ C)
    (hsca : ∀ ξ, IsScatteredField c omega (deps ξ) E0 (Es ξ))
    (heff : ∃ epsEff : Space → ℂ, IsScatteredField c omega epsEff E0 (ensAvg P Es)) (x : Space) :
    meanExtPower P eps0 omega deps E0 Es x = barExtPower P eps0 omega deps E0 Es x ∧
    meanAbsPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + tildeAbsPower P eps0 omega deps E0 Es x ∧
    meanScaPower P mu0 omega Es x = barScaPower P mu0 omega Es x + tildeScaPower P mu0 omega Es x ∧
    barExtPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + tildeAbsPower P eps0 omega deps E0 Es x +
        barScaPower P mu0 omega Es x + tildeScaPower P mu0 omega Es x ∧
    barExtPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x + barScaPower P mu0 omega Es x ∧
    tildeAbsPower P eps0 omega deps E0 Es x + tildeScaPower P mu0 omega Es x = 0 ∧
    meanAbsPower P eps0 omega deps E0 Es x =
      barAbsPower P eps0 omega deps E0 Es x - tildeScaPower P mu0 omega Es x :=
  Arxiv2001_06227.main P eps0 mu0 c omega heps0 hmu0 hc homega hvac deps E0 Es hmeas hsmooth
    hbound hsca heff x
