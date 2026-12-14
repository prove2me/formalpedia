-- Prove2me | solution 1 for GaussRepeaterNoGo.faithful_two_mode_squeezed_probe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:18:04.498917+00:00
-- url     : https://prove2.me/submissions/9d2a3aa6-d725-44f6-bd26-6f27e3aa845b

import Mathlib
import Definitions.hex_a9.hex_54.Def_BosonicLearn_husimiQ
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic
import Theorems.hex_da.hex_9f.Thm_BosonicLearn_husimi_fourier
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic)

open MeasureTheory
open scoped ENNReal

namespace GaussRepeaterNoGo

private noncomputable def homPhase (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

private theorem phase_cont (t : ℝ) : Continuous (homPhase t) := by unfold homPhase; fun_prop

private theorem phase_norm (t x : ℝ) : ‖homPhase t x‖ = 1 := by
  simp [homPhase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_integrable (t : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x => homPhase t x * f x) :=
  hf.bdd_mul (phase_cont t).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => le_of_eq (phase_norm t x)))

private theorem positive_parts (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hx' := (not_le.mp hx).le
    rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), zero_sub, neg_neg]

/-- A real integrable signed density is determined by the characteristic function of its signed measure. -/
private theorem real_transform_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hchar : ∀ t, (∫ x, homPhase t x * (f x : ℂ)) = 0) : f =ᵐ[volume] 0 := by
  let p (x : ℝ) := ENNReal.ofReal (f x)
  let q (x : ℝ) := ENNReal.ofReal (-f x)
  let μ := volume.withDensity p
  let ν := volume.withDensity q
  have hp : AEMeasurable p volume := hf.aemeasurable.ennreal_ofReal
  have hq : AEMeasurable q volume := hf.neg.aemeasurable.ennreal_ofReal
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.withDensity p) Set.univ < ⊤
    rw [withDensity_apply p MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      hf.hasFiniteIntegral⟩
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.withDensity q) Set.univ < ⊤
    rw [withDensity_apply q MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
      hf.hasFiniteIntegral⟩
  have hμν : μ = ν := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_apply_real]
    change (∫ x, homPhase t x ∂volume.withDensity p) = ∫ x, homPhase t x ∂volume.withDensity q
    rw [integral_withDensity_eq_integral_toReal_smul₀ hp (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hq (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [p, q, Complex.real_smul]
    change (∫ x, ((max (f x) 0 : ℝ) : ℂ) * homPhase t x) =
      (∫ x, ((max (-f x) 0 : ℝ) : ℂ) * homPhase t x)
    have hp' : Integrable (fun x => ((max (f x) 0 : ℝ) : ℂ) * homPhase t x) := by
      have H := phase_integrable t (Complex.ofRealCLM.integrable_comp (hf.sup (integrable_zero ℝ ℝ volume)))
      exact H.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    have hq' : Integrable (fun x => ((max (-f x) 0 : ℝ) : ℂ) * homPhase t x) := by
      have H := phase_integrable t (Complex.ofRealCLM.integrable_comp (hf.neg.sup (integrable_zero ℝ ℝ volume)))
      exact H.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
    apply sub_eq_zero.mp
    rw [← integral_sub hp' hq']
    calc
      _ = ∫ x, homPhase t x * (f x : ℂ) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← sub_mul, ← Complex.ofReal_sub, positive_parts]
        exact mul_comm _ _
      _ = 0 := hchar t
  have he : p =ᵐ[volume] q := (withDensity_eq_iff_of_sigmaFinite hp hq).mp hμν
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  change max (f x) 0 = max (-f x) 0 at hr
  change f x = 0
  rw [← positive_parts (f x), hr, sub_self]

private theorem phase_conj (t x : ℝ) : star (homPhase t x) = homPhase (-t) x := by
  rw [homPhase, homPhase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private theorem transform_conj_zero {F : ℝ → ℂ} (hF : Integrable F)
    (h : ∀ t, (∫ x, homPhase t x * F x) = 0) (t : ℝ) :
    (∫ x, homPhase t x * star (F x)) = 0 := by
  have hEq : (∫ x, homPhase t x * star (F x)) = Complex.conjCLE (∫ x, homPhase (-t) x * F x) := by
    rw [← Complex.conjCLE.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards [] with x
    change homPhase t x * star (F x) = star (homPhase (-t) x * F x)
    rw [star_mul, phase_conj, neg_neg, mul_comm]
  rw [hEq,h,map_zero]

/-- Equality of the real-frequency Fourier integrals of two L¹ complex functions implies almost-everywhere equality. -/
theorem homodyne_fourier_ae_unique (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g)
    (he : ∀ t : ℝ, (∫ x, homPhase t x * f x) = ∫ x, homPhase t x * g x) :
    f =ᵐ[volume] g := by
  let F (x : ℝ) := f x - g x
  have hF : Integrable F := hf.sub hg
  have h (t : ℝ) : (∫ x, homPhase t x * F x) = 0 := by
    simp only [F, mul_sub, integral_sub (phase_integrable t hf) (phase_integrable t hg), he t, sub_self]
  have hc (t : ℝ) := transform_conj_zero hF h t
  have hconj : Integrable (fun x => star (F x)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have hre (t : ℝ) : (∫ x, homPhase t x * ((F x).re : ℂ)) = 0 := by
    have hz : (∫ x, homPhase t x * (F x + star (F x))) = 0 := by
      simp only [mul_add, integral_add (phase_integrable t hF) (phase_integrable t hconj), h t, hc t, add_zero]
    have heq (x : ℝ) : F x + star (F x) = 2 * ((F x).re : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    simp_rw [heq, ← mul_left_comm (2 : ℂ), integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have him (t : ℝ) : (∫ x, homPhase t x * ((F x).im : ℂ)) = 0 := by
    have hz : (∫ x, homPhase t x * (F x - star (F x))) = 0 := by
      simp only [mul_sub, integral_sub (phase_integrable t hF) (phase_integrable t hconj), h t, hc t, sub_self]
    have heq (x : ℝ) : F x - star (F x) = (2 * Complex.I) * ((F x).im : ℂ) := by
      apply Complex.ext <;> simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring
    simp_rw [heq, ← mul_left_comm (2 * Complex.I), integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hr := real_transform_zero (Complex.reCLM.integrable_comp hF) hre
  have hi := real_transform_zero (Complex.imCLM.integrable_comp hF) him
  filter_upwards [hr,hi] with x hrx hix
  apply sub_eq_zero.mp
  exact Complex.ext hrx hix

end GaussRepeaterNoGo

open MeasureTheory Matrix

namespace GaussRepeaterNoGo

/-- The scalar inversion kernel that arises when a joint Gaussian characteristic function is conditioned on a homodyne record. -/
theorem gaussian_homodyne_fourier_identity (a : ℝ) (ha : 0 < a) (b c : ℂ) (u : ℝ) :
    (∫ x : ℝ, Complex.exp (Complex.I * u * x) *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c)) =
    ((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ) *
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let A : ℂ := -(1 / (4 * (a : ℂ)))
  let B : ℂ := Complex.I * u - Complex.I * b / (2 * (a : ℂ))
  let C : ℂ := b ^ 2 / (4 * (a : ℂ)) + c
  have hA : A.re < 0 := by
    dsimp [A]
    have ht : 0 < 1 / (4 * a) := by positivity
    exact_mod_cast (neg_lt_zero.mpr ht : -(1 / (4 * a)) < 0)
  have he (x : ℝ) : Complex.exp (Complex.I * u * x) *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c) =
        Complex.exp (A * x ^ 2 + B * x + C) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [A,B,C]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic hA B C]
  dsimp [A,B,C]
  rw [neg_neg]
  congr 1
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The quadratic form in a Gaussian channel's characteristic-function action transforms by covariance congruence. -/
theorem gaussian_channel_quadratic {I O : Type} [Fintype I] [Fintype O]
    (X : Matrix O I ℝ) (V : Matrix I I ℝ) (Y : Matrix O O ℝ) (u : O → ℝ) :
    (X.transpose *ᵥ u) ⬝ᵥ (V *ᵥ (X.transpose *ᵥ u)) + u ⬝ᵥ (Y *ᵥ u) =
      u ⬝ᵥ ((X * V * X.transpose + Y) *ᵥ u) := by
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  calc
    _ = (u ᵥ* X) ⬝ᵥ (V *ᵥ (X.transpose *ᵥ u)) := by
      rw [Matrix.mulVec_transpose X u]
    _ = u ⬝ᵥ (X *ᵥ (V *ᵥ (X.transpose *ᵥ u))) := (Matrix.dotProduct_mulVec u X _).symm
    _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end GaussRepeaterNoGo


open MeasureTheory

namespace GaussRepeaterNoGo

/-- The Gaussian form of a homodyne outcome density follows almost everywhere from its joint characteristic function. -/
theorem gaussian_homodyne_ae_profile (a : ℝ) (ha : 0 < a) (b c : ℂ)
    (f : ℝ → ℂ) (hf : Integrable f)
    (hchar : ∀ u : ℝ, (∫ x : ℝ, Complex.exp (Complex.I * u * x) * f x) =
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c)) :
    f =ᵐ[volume] fun x => (((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let N := ((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ)
  have hn : N ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero
    (by exact_mod_cast Real.pi_ne_zero) (one_div_ne_zero (mul_ne_zero (by norm_num) ha'))))
  let F (x : ℝ) := N⁻¹ * Complex.exp (((b - Complex.I * x) ^ 2) / (4 * (a : ℂ)) + c)
  change f =ᵐ[volume] F
  have hF : Integrable F := by
    let A : ℂ := -(1 / (4 * (a : ℂ)))
    let B : ℂ := -Complex.I * b / (2 * (a : ℂ))
    let C : ℂ := b ^ 2 / (4 * (a : ℂ)) + c
    have hA : A.re < 0 := by
      dsimp [A]
      have ht : 0 < 1 / (4 * a) := by positivity
      exact_mod_cast (neg_lt_zero.mpr ht : -(1 / (4 * a)) < 0)
    refine ((integrable_cexp_quadratic' hA B C).const_mul N⁻¹).congr ?_
    filter_upwards [] with x
    dsimp [F]
    congr 2
    dsimp [A,B,C]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  apply homodyne_fourier_ae_unique f F hf hF
  intro t
  have hφ (x : ℝ) : homPhase t x = Complex.exp (Complex.I * t * x) := by
    unfold homPhase
    congr 1
    ring
  simp_rw [hφ, hchar]
  trans N⁻¹ * (N * Complex.exp (-(a : ℂ) * t ^ 2 + b * t + c))
  · rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · simp only [F]
    simp_rw [mul_left_comm (Complex.exp (Complex.I * t * (_ : ℝ))) N⁻¹]
    rw [integral_const_mul]
    rw [gaussian_homodyne_fourier_identity a ha b c t]

/-- Dividing the joint Gaussian density by the record marginal leaves the Schur-complement variance and the conditional mean. -/
theorem homodyne_schur_exponent (v α q m z x : ℝ) (hv : v ≠ 0) :
    (((-(α : ℂ) / 2 + Complex.I * (z : ℂ) - Complex.I * (x : ℂ)) ^ 2) / (v : ℂ) -
      (q : ℂ) / 4 + Complex.I * (m : ℂ)) =
    ((Complex.I * (z : ℂ) - Complex.I * (x : ℂ)) ^ 2) / (v : ℂ) -
      ((q : ℂ) - (α : ℂ)^2 / (v : ℂ)) / 4 +
      Complex.I * ((m : ℂ) + (α : ℂ) * ((x : ℂ) - (z : ℂ)) / (v : ℂ)) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

end GaussRepeaterNoGo


open MeasureTheory

namespace GaussRepeaterNoGo

/-- The same conditional characteristic-function profile with the published one-coordinate record type. -/
theorem gaussian_homodyne_fin_one_profile (a : ℝ) (ha : 0 < a) (b c : ℂ)
    (f : (Fin 1 → ℝ) → ℂ) (hf : Integrable f)
    (hchar : ∀ u : ℝ, (∫ x : Fin 1 → ℝ, Complex.exp (Complex.I * ((u * x 0 : ℝ) : ℂ)) * f x) =
      Complex.exp (-(a : ℂ) * u ^ 2 + b * u + c)) :
    f =ᵐ[volume] fun x => (((Real.pi : ℂ) / (1 / (4 * (a : ℂ)))) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp (((b - Complex.I * x 0) ^ 2) / (4 * (a : ℂ)) + c) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hes := he.symm e
  let g (x : ℝ) := f (e.symm x)
  have hg : Integrable g := hes.integrable_comp_of_integrable hf
  have hgchar (t : ℝ) : (∫ x : ℝ, Complex.exp (Complex.I * t * x) * g x) =
      Complex.exp (-(a : ℂ) * t ^ 2 + b * t + c) := by
    have h := hes.integral_comp' (fun y : Fin 1 → ℝ => Complex.exp (Complex.I * ((t * y 0 : ℝ) : ℂ)) * f y)
    simpa [g, e, Complex.ofReal_mul, mul_assoc] using h.trans (hchar t)
  have hr := gaussian_homodyne_ae_profile a ha b c g hg hgchar
  filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hr] with x hx
  simp only [Function.comp_def, g, MeasurableEquiv.symm_apply_apply] at hx
  exact hx

end GaussRepeaterNoGo

open MeasureTheory

namespace GaussRepeaterNoGo

noncomputable def correlatedKernel (r u v : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-((p.1 : ℂ)^2 + (p.2 : ℂ)^2)/2 + (r : ℂ)*p.1*p.2 +
    Complex.I*((u : ℂ)*p.1 + (v : ℂ)*p.2))

private theorem correlatedKernel_integrable {r : ℝ} (hr : |r| < 1) (u v : ℝ) :
    Integrable (correlatedKernel r u v) := by
  let a := (1 - |r|)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hg : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) := integrable_exp_neg_mul_sq ha
  apply (hg.mul_prod hg).mono' (by unfold correlatedKernel; fun_prop)
  filter_upwards [] with p
  rw [correlatedKernel, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : -((p.1 : ℂ)^2 + (p.2 : ℂ)^2)/2 + (r : ℂ)*p.1*p.2 +
      Complex.I*((u : ℂ)*p.1 + (v : ℂ)*p.2) =
      ((-(p.1^2 + p.2^2)/2 + r*p.1*p.2 : ℝ) : ℂ) + Complex.I * ((u*p.1+v*p.2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  have hn : r*p.1*p.2 ≤ |r| * ((p.1^2 + p.2^2) / 2) := by
    calc
      r*p.1*p.2 ≤ |r * p.1 * p.2| := le_abs_self _
      _ = |r| * (|p.1| * |p.2|) := by rw [abs_mul,abs_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]) (abs_nonneg r)
  dsimp [a]
  linarith only [hn]

private theorem principalSqrt (a : ℝ) (ha : 0 ≤ a) :
    (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- Fourier integral of a correlated bivariate Gaussian in the quadrature convention. -/
theorem correlated_gaussian_fourier {r : ℝ} (hr : |r| < 1) (u v : ℝ) :
    (∫ p, correlatedKernel r u v p) =
      (2 * (Real.pi : ℂ) / (Real.sqrt (1-r^2) : ℝ)) *
      Complex.exp (-(((u^2 + 2*r*u*v + v^2)/(2*(1-r^2)) : ℝ) : ℂ)) := by
  have hr' : 0 < 1-r^2 := by nlinarith [abs_lt.mp hr |>.1, abs_lt.mp hr |>.2]
  have hn : ((1-r^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  let A : ℂ := -(1 / 2 : ℂ)
  let B (y : ℝ) : ℂ := (r : ℂ)*y + Complex.I*u
  let C (y : ℝ) : ℂ := -(y : ℂ)^2/2 + Complex.I*v*y
  have ha : A.re < 0 := by norm_num [A, Complex.div_re]
  change (∫ p, correlatedKernel r u v p ∂(volume.prod volume)) = _
  rw [← integral_prod_swap (correlatedKernel r u v)]
  have hi := integral_prod (correlatedKernel r u v ∘ Prod.swap) (correlatedKernel_integrable hr u v).swap
  rw [show (∫ z, correlatedKernel r u v z.swap ∂(volume.prod volume)) = ∫ y, ∫ x, correlatedKernel r u v (x,y) from hi]
  have hval (y : ℝ) : (∫ x : ℝ, correlatedKernel r u v (x,y)) =
      (((2 * Real.pi : ℝ) : ℂ) ^ (1/2 : ℂ)) * Complex.exp (C y - B y ^ 2 / (4*A)) := by
    have h (x : ℝ) : correlatedKernel r u v (x,y) = Complex.exp (A*x^2 + B y*x + C y) := by
      unfold correlatedKernel A B C
      congr 1
      ring
    simp_rw [h,integral_cexp_quadratic ha]
    congr 2
    dsimp [A]
    push_cast
    ring
  simp_rw [hval,integral_const_mul]
  let A' : ℂ := -(((1-r^2 : ℝ) : ℂ)) / 2
  let C' : ℂ := -((u^2 : ℝ) : ℂ) / 2
  have ha' : A'.re < 0 := by
    have h : -(1-r^2)/2 < 0 := by linarith
    dsimp [A']
    exact_mod_cast h
  have hrest (y : ℝ) : C y - B y ^ 2 / (4*A) =
      A'*y^2 + (Complex.I *((r*u+v : ℝ) : ℂ))*y + C' := by
    dsimp [A,B,C,A',C']
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hrest, integral_cexp_quadratic ha']
  have hN : (Real.pi : ℂ) / -A' = ((2 * Real.pi / (1-r^2) : ℝ) : ℂ) := by
    dsimp [A']
    rw [neg_div, neg_neg, div_div_eq_mul_div]
    push_cast
    ring
  rw [hN, principalSqrt _ (by positivity), principalSqrt _ (by positivity), ← mul_assoc]
  have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi / (1-r^2)) =
      2 * Real.pi / Real.sqrt (1-r^2) := by
    rw [Real.sqrt_div (by positivity), ← mul_div_assoc, Real.mul_self_sqrt (by positivity)]
  have hs' := congrArg ((↑) : ℝ → ℂ) hs
  push_cast at hs'
  rw [hs']
  congr 2
  dsimp [A', C']
  have hn' : (1 - (r : ℂ)^2) ≠ 0 := by push_cast at hn; exact hn
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end GaussRepeaterNoGo

open scoped ENNReal ComplexOrder
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace GaussRepeaterNoGo

def equalOccupation (m : ℕ) : Occupation (Fin 2) := fun _ => m

private theorem equalOccupation_injective : Function.Injective equalOccupation :=
  fun _ _ h => congrFun h 0

private theorem equalOccupation_mem {u : Occupation (Fin 2)} :
    u ∈ Set.range equalOccupation ↔ u 0 = u 1 := by
  constructor
  · rintro ⟨m,rfl⟩
    rfl
  · intro h
    refine ⟨u 0,?_⟩
    funext j
    fin_cases j <;> simp [equalOccupation,h]

theorem sum_equalOccupation {R : Type} [AddCommMonoid R] [TopologicalSpace R]
    {f : Occupation (Fin 2) → R} {a : R}
    (hzero : ∀ u, u 0 ≠ u 1 → f u = 0) (hs : HasSum (fun m => f (equalOccupation m)) a) :
    HasSum f a := by
  exact (equalOccupation_injective.hasSum_iff (fun u hu => hzero u (mt equalOccupation_mem.mpr hu))).mp hs

/-- Normalized Schmidt amplitudes of the two-mode squeezed probe in the occupation basis. -/
noncomputable def squeezedProbeCoeff (r : ℝ) (u : Occupation (Fin 2)) : ℂ :=
  if u 0 = u 1 then (Real.sqrt (1-r^2) * r ^ (u 0) : ℝ) else 0

private theorem squeezedProbeCoeff_hasSum (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun u => ‖squeezedProbeCoeff r u‖^2) 1 := by
  have hr2 : r^2 < 1 := by nlinarith
  have hn : 1 - r^2 ≠ 0 := sub_ne_zero.mpr hr2.ne'
  apply sum_equalOccupation (fun u hu => by simp [squeezedProbeCoeff,hu])
  have h := (hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (1-r^2)
  rw [mul_inv_cancel₀ hn] at h
  refine h.congr_fun fun m => ?_
  simp [squeezedProbeCoeff,equalOccupation,abs_of_nonneg hr, mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hr2.le), ← pow_mul, Nat.mul_comm]

private noncomputable def squeezedProbeVector (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : Hilbert (Occupation (Fin 2)) :=
  ⟨squeezedProbeCoeff r, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa using (squeezedProbeCoeff_hasSum r hr hr').summable)⟩

private theorem pureTraceClass {J : Type} (v : Hilbert J) : IsTraceClass (rankOne v) := by
  let s (n : ℕ) := if n=0 then v else 0
  have hs : Summable (fun n => ‖s n‖ * ‖s n‖) := by
    apply (hasSum_ite_eq (0 : ℕ) (‖v‖ * ‖v‖)).summable.congr
    intro n
    by_cases hn : n = 0 <;> simp [s,hn]
  refine ⟨⟨s,s,hs,fun i j => ?_⟩⟩
  unfold rankOne
  symm
  rw [tsum_eq_single 0]
  · simp [s]
  · intro n hn
    simp [s,hn]

private theorem purePositive {J : Type} (v : Hilbert J) : IsPosOp (rankOne v) := by
  intro s z
  have hg : (∑ i ∈ s, ∑ j ∈ s, star (z i) * rankOne v i j * z j) =
      (∑ i ∈ s, star (z i) * v i) * star (∑ i ∈ s, star (z i) * v i) := by
    rw [show star (∑ i ∈ s, star (z i) * v i) = ∑ i ∈ s, star (v i) * z i by
      simp only [star_sum,star_mul,star_star], Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold rankOne
    ring
  rw [hg, Complex.star_def, Complex.mul_conj]
  exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩

/-- The diagonal Schmidt vector gives a genuine density on the full two-mode Fock basis. -/
noncomputable def squeezedProbeState (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : State (Occupation (Fin 2)) := by
  let v := squeezedProbeVector r hr hr'
  have hdiagonal (u : Occupation (Fin 2)) : (rankOne v u u).re = ‖squeezedProbeCoeff r u‖^2 := by
    unfold rankOne
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rfl
  have htr := (squeezedProbeCoeff_hasSum r hr hr').congr_fun hdiagonal
  exact ⟨rankOne v, pureTraceClass v, purePositive v, htr.summable, htr.tsum_eq⟩

/-- For positive squeezing parameter, every diagonal entry of the input marginal is strictly positive. -/
theorem squeezedProbe_marginal_faithful (r : ℝ) (hr : 0 < r) (hr' : r < 1) (m : ℕ) :
    (∑' j : ℕ, ((squeezedProbeState r hr.le hr').coefficients ![m,j] ![m,j]).re) =
      (1-r^2) * (r^2)^m ∧ 0 < (1-r^2) * (r^2)^m := by
  have hr2 : r^2 < 1 := by nlinarith
  refine ⟨?_,mul_pos (sub_pos.mpr hr2) (pow_pos (sq_pos_of_pos hr) _)⟩
  change (∑' j : ℕ, ((squeezedProbeCoeff r ![m,j]) * star (squeezedProbeCoeff r ![m,j])).re) = _
  rw [tsum_eq_single m]
  · have he : squeezedProbeCoeff r ![m,m] = ((Real.sqrt (1-r^2) * r^m : ℝ) : ℂ) := by simp [squeezedProbeCoeff]
    rw [he, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_two,
      mul_pow, Real.sq_sqrt (sub_nonneg.mpr hr2.le), ← pow_mul, ← pow_mul, Nat.mul_comm m 2]
  · intro j hj
    simp [squeezedProbeCoeff, Ne.symm hj]

end GaussRepeaterNoGo

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open BosonicLearn (coherentVector husimiQ)

namespace GaussRepeaterNoGo

private noncomputable def probeAmp (β : Fin 2 ⊕ Fin 2 → ℝ) (i : Fin 2) : ℂ :=
  ((β (Sum.inl i) : ℂ) + Complex.I * (β (Sum.inr i) : ℂ)) / (Real.sqrt 2 : ℂ)

private def probeNormSq (β : Fin 2 ⊕ Fin 2 → ℝ) : ℝ :=
  β (Sum.inl 0)^2 + β (Sum.inl 1)^2 + β (Sum.inr 0)^2 + β (Sum.inr 1)^2

private theorem coherentDiagonal (β : Fin 2 ⊕ Fin 2 → ℝ) (m : ℕ) :
    coherentVector β (equalOccupation m) = (Real.exp (-probeNormSq β / 4) : ℂ) *
      (probeAmp β 0 * probeAmp β 1)^m / (Nat.factorial m : ℂ) := by
  let C (i : Fin 2) : ℂ := Real.exp (-(β (Sum.inl i)^2 + β (Sum.inr i)^2) / 4)
  let b (i : Fin 2) : ℂ := (β (Sum.inl i) : ℂ) + Complex.I * (β (Sum.inr i) : ℂ)
  let f : ℂ := Real.sqrt (Nat.factorial m)
  let d : ℂ := Real.sqrt 2
  have hf : f ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos m))).ne'
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  have hf2 : f*f = (Nat.factorial m : ℂ) := by
    dsimp [f]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  have hC : C 0 * C 1 = (Real.exp (-probeNormSq β / 4) : ℂ) := by
    unfold C probeNormSq
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [coherentVector, Fin.prod_univ_two]
  change (C 0 * b 0 ^ m / (d^m * f)) * (C 1 * b 1 ^ m / (d^m*f)) =
    (Real.exp (-probeNormSq β / 4) : ℂ) * (b 0 / d * (b 1 / d))^m / (Nat.factorial m : ℂ)
  rw [← hC, ← hf2, mul_pow, div_pow, div_pow]
  field_simp

private theorem squeezedProbeOverlap (r : ℝ) (β : Fin 2 ⊕ Fin 2 → ℝ) :
    (∑' m, star (squeezedProbeCoeff r m) * coherentVector β m) =
      ((Real.sqrt (1-r^2) * Real.exp (-probeNormSq β / 4) : ℝ) : ℂ) *
      Complex.exp ((r : ℂ) * probeAmp β 0 * probeAmp β 1) := by
  let D : ℂ := ((Real.sqrt (1-r^2) * Real.exp (-probeNormSq β / 4) : ℝ) : ℂ)
  let a : ℂ := (r : ℂ) * probeAmp β 0 * probeAmp β 1
  have hs := (NormedSpace.expSeries_div_hasSum_exp a).mul_left D
  rw [← Complex.exp_eq_exp_ℂ] at hs
  exact (sum_equalOccupation (fun m hm => by simp [squeezedProbeCoeff,hm]) (hs.congr_fun (fun m => by
    rw [coherentDiagonal]
    rw [show squeezedProbeCoeff r (equalOccupation m) = ((Real.sqrt (1-r^2) * r^m : ℝ) : ℂ) by
      simp [squeezedProbeCoeff,equalOccupation], Complex.star_def, Complex.conj_ofReal]
    dsimp only [D,a]
    push_cast
    rw [mul_pow, mul_pow]
    ring))).tsum_eq

private theorem squeezedProbeQ (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (β : Fin 2 ⊕ Fin 2 → ℝ) :
    husimiQ (squeezedProbeState r hr hr').coefficients β = (1-r^2) / (2 * Real.pi)^2 *
      Real.exp (-probeNormSq β / 2 + r * (β (Sum.inl 0)*β (Sum.inl 1) - β (Sum.inr 0)*β (Sum.inr 1))) := by
  let f (m : Occupation (Fin 2)) := star (squeezedProbeCoeff r m) * coherentVector β m
  unfold husimiQ
  change (2 * Real.pi) ^ (-(2 : ℝ)) * (∑' u, ∑' v,
    star (coherentVector β u) * (squeezedProbeCoeff r u * star (squeezedProbeCoeff r v)) * coherentVector β v).re = _
  have hterm (u v : Occupation (Fin 2)) :
      star (coherentVector β u) * (squeezedProbeCoeff r u * star (squeezedProbeCoeff r v)) * coherentVector β v =
        star (f u) * f v := by simp [f,star_mul]; ring
  simp_rw [hterm,tsum_mul_left,tsum_mul_right,← tsum_star]
  change (2 * Real.pi) ^ (-(2 : ℝ)) * (star (∑' m, f m) * (∑' v, f v)).re = _
  have hsq (z : ℂ) : (star z * z).re = ‖z‖^2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm, Complex.ofReal_re]
  have hr2 : 0 ≤ 1-r^2 := by nlinarith
  rw [hsq, show ∑' m, f m = _ from squeezedProbeOverlap r β]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_exp, mul_pow, mul_pow,
    Real.sq_sqrt hr2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add]
  have harg : ((2 : ℕ) : ℝ) * (-probeNormSq β / 4) + ((2 : ℕ) : ℝ) * ((r : ℂ) * (probeAmp β 0 * probeAmp β 1)).re =
      -probeNormSq β / 2 + r * (β (Sum.inl 0)*β (Sum.inl 1) - β (Sum.inr 0)*β (Sum.inr 1)) := by
    rw [Complex.re_ofReal_mul]
    have e : probeAmp β 0 * probeAmp β 1 =
        (((β (Sum.inl 0) : ℂ) + Complex.I * (β (Sum.inr 0) : ℂ)) *
          ((β (Sum.inl 1) : ℂ) + Complex.I * (β (Sum.inr 1) : ℂ))) / ((2 : ℝ) : ℂ) := by
      rw [probeAmp,probeAmp,div_mul_div_comm,← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    rw [e,Complex.div_ofReal_re]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hpow : (2 * Real.pi) ^ (-(2 : ℝ)) = ((2 * Real.pi)^2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rw [harg, hpow]
  ring

private def groupQuadratures : (Fin 2 ⊕ Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).trans
    ((MeasurableEquiv.finTwoArrow (α := ℝ)).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))

private theorem groupQuadratures_preserves : MeasurePreserving groupQuadratures volume volume :=
  ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ))

private noncomputable def probeExponent (r : ℝ) (t : Fin 2 ⊕ Fin 2 → ℝ) : ℝ :=
  -((1+r^2) * probeNormSq t + 4*r*(t (Sum.inl 0)*t (Sum.inl 1) - t (Sum.inr 0)*t (Sum.inr 1))) / (4*(1-r^2))

private theorem squeezedProbeHusimiFourier (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (t : Fin 2 ⊕ Fin 2 → ℝ) :
    (∫ β : Fin 2 ⊕ Fin 2 → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) *
      (husimiQ (squeezedProbeState r hr hr').coefficients β : ℂ)) =
        (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) * Complex.exp ((probeExponent r t : ℝ) : ℂ) := by
  let a := t (Sum.inl 0)
  let b := t (Sum.inl 1)
  let c := t (Sum.inr 0)
  let d := t (Sum.inr 1)
  let G (p : (ℝ × ℝ) × (ℝ × ℝ)) := correlatedKernel r a b p.1 * correlatedKernel (-r) c d p.2
  let K : ℂ := ((1-r^2) / (2*Real.pi)^2 : ℝ)
  have hrt : |r| < 1 := by rwa [abs_of_nonneg hr]
  have hrn : |-r| < 1 := by rwa [abs_neg]
  have hr2 : 0 < 1-r^2 := by nlinarith
  have hpoint (β : Fin 2 ⊕ Fin 2 → ℝ) :
      Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) *
      (husimiQ (squeezedProbeState r hr hr').coefficients β : ℂ) = K * G (groupQuadratures β) := by
    rw [squeezedProbeQ r hr hr']
    have hcoords : groupQuadratures β = ((β (Sum.inl 0), β (Sum.inl 1)), (β (Sum.inr 0), β (Sum.inr 1))) := rfl
    rw [hcoords]
    dsimp [G, K, correlatedKernel, a,b,c,d]
    change _ = K * (Complex.exp _ * Complex.exp _)
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, probeNormSq, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpoint, integral_const_mul]
  rw [groupQuadratures_preserves.integral_comp' G]
  change K * (∫ p, G p ∂(volume.prod volume)) = _
  unfold G
  rw [integral_prod_mul, correlated_gaussian_fourier hrt, correlated_gaussian_fourier hrn]
  have hnorm : K * ((2 * (Real.pi : ℂ) / (Real.sqrt (1-r^2) : ℝ)) *
      (2 * (Real.pi : ℂ) / (Real.sqrt (1-(-r)^2) : ℝ))) = 1 := by
    rw [neg_sq, ← pow_two]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs : (Real.sqrt (1-r^2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr2).ne'
    unfold K
    push_cast
    have hss : (Real.sqrt (1-r^2) : ℂ)^2 = ((1-r^2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hr2.le]
    rw [div_pow, hss]
    push_cast
    field_simp
    apply div_self
    exact_mod_cast hr2.ne'
  calc
    _ = (K * ((2 * (Real.pi : ℂ) / (Real.sqrt (1-r^2) : ℝ)) *
          (2 * (Real.pi : ℂ) / (Real.sqrt (1-(-r)^2) : ℝ)))) *
          Complex.exp (-(((a^2 + 2*r*a*b + b^2)/(2*(1-r^2)) : ℝ) : ℂ) +
            -(((c^2 + 2*(-r)*c*d + d^2)/(2*(1-(-r)^2)) : ℝ) : ℂ)) := by rw [Complex.exp_add]; ring
    _ = _ := by
      rw [hnorm, one_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hnorm' : (∑ j, t j ^ 2) = probeNormSq t := by
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, probeNormSq, add_assoc]
      rw [hnorm']
      unfold probeExponent
      norm_cast
      dsimp [a,b,c,d,probeNormSq]
      rw [neg_sq]
      field_simp
      ring

/-- A single faithful two-mode squeezed probe has a centered Gaussian Weyl characteristic. -/
theorem squeezed_probe_gaussian_core (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hFourier : ∀ t : Fin 2 ⊕ Fin 2 → ℝ,
      (∫ β : Fin 2 ⊕ Fin 2 → ℝ, Complex.exp (Complex.I * ((∑ j, t j * β j : ℝ) : ℂ)) *
        (husimiQ (squeezedProbeState r hr hr').coefficients β : ℂ)) =
          (Real.exp (-(∑ j, t j ^ 2) / 4) : ℂ) *
          QAlgorithms.Papers.Independent.Support50.P14.oscillatorCharacteristic
            (squeezedProbeState r hr hr').coefficients
            (fun a : Fin 2 × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1))) :
    ∀ t : Fin 2 ⊕ Fin 2 → ℝ,
      QAlgorithms.Papers.Independent.Support50.P14.oscillatorCharacteristic
        (squeezedProbeState r hr hr').coefficients
        (fun a : Fin 2 × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) =
        Complex.exp ((probeExponent r t : ℝ) : ℂ) := by
  intro t
  have he := (hFourier t).symm.trans (squeezedProbeHusimiFourier r hr hr' t)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) he

end GaussRepeaterNoGo

namespace GaussRepeaterNoGo

theorem _root_.solution (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    ∃ ρ : State (Occupation (Fin 2)),
      (∀ u v, ρ.coefficients u v =
        (if u 0 = u 1 ∧ v 0 = v 1 then (((1-r^2) * r^(u 0 + v 0) : ℝ) : ℂ) else 0)) ∧
      (∀ m : ℕ, (∑' j : ℕ, (ρ.coefficients ![m,j] ![m,j]).re) = (1-r^2) * (r^2)^m ∧
        0 < (1-r^2) * (r^2)^m) ∧
      (∀ t : Fin 2 ⊕ Fin 2 → ℝ,
        oscillatorCharacteristic ρ.coefficients
          (fun a : Fin 2 × Fin 2 => if a.2 = 0 then t (Sum.inl a.1) else t (Sum.inr a.1)) =
          Complex.exp ((-((1+r^2)*(t (Sum.inl 0)^2 + t (Sum.inl 1)^2 + t (Sum.inr 0)^2 + t (Sum.inr 1)^2) +
            4*r*(t (Sum.inl 0)*t (Sum.inl 1) - t (Sum.inr 0)*t (Sum.inr 1))) / (4*(1-r^2)) : ℝ) : ℂ)) := by
  let σ := squeezedProbeState r hr.le hr'
  refine ⟨σ,?_,squeezedProbe_marginal_faithful r hr hr',?_⟩
  · intro u v
    change squeezedProbeCoeff r u * star (squeezedProbeCoeff r v) = _
    by_cases hu : u 0 = u 1 <;> by_cases hv : v 0 = v 1 <;>
      simp only [squeezedProbeCoeff, hu, hv, and_self, if_true, if_false, and_false, false_and, mul_zero,
        zero_mul, star_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [pow_add]
    have hs : (Real.sqrt (1-r^2))^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
    norm_cast
    simp only [← hu, ← hv]
    calc
      _ = (Real.sqrt (1-r^2))^2 * (r^(u 0) * r^(v 0)) := by ring
      _ = _ := by rw [hs]
  · exact squeezed_probe_gaussian_core r hr.le hr' (BosonicLearn.husimi_fourier σ).2.2.2.2

end GaussRepeaterNoGo
