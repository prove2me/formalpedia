-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_discrete_chirp_eigenphase
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:20:44.03236+00:00
-- url     : https://prove2.me/submissions/4f0daa14-cf4c-4ae2-9b3d-f4c7e79a9267

import Mathlib
import Theorems.hex_6b.hex_7f.Thm_section5_elementary_centered_qft
import Theorems.hex_0f.hex_6e.Thm_QuantumLTF_Membership_Supplement_qht_modulated_scaled_poisson
import Theorems.hex_ea.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_lattice_tail
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Theorems.hex_0c.hex_5f.Thm_QuantumLTF_Membership_Supplement_qht_generating_derivative
import Theorems.hex_27.hex_d0.Thm_QuantumLTF_Membership_Supplement_qht_cauchy_interchange
open MeasureTheory QuantumLTF.Membership.Supplement Polynomial
open scoped FourierTransform
set_option autoImplicit false

theorem oscillator_fourier_gaussian (A B C : ℂ) (hA : 0 < A.re) (y : ℝ) :
    𝓕 (fun x : ℝ =>
      Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x+C)) y =
      (1 / A^(1/2:ℂ)) * Complex.exp (-(Real.pi:ℂ)/A*((y:ℂ)+Complex.I*B)^2+C) := by
  let f (x : ℝ) := Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x)
  have he : (fun x : ℝ => Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x+C)) =
      fun x => f x * Complex.exp C := by
    funext x
    exact Complex.exp_add _ _
  rw [he, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul,← mul_assoc,integral_mul_const]
  have hfint :
      (∫ v : ℝ, Complex.exp (↑(-2*Real.pi*v*y)*Complex.I)*f v) = 𝓕 f y := by
    simpa only [smul_eq_mul] using (Real.fourier_real_eq_integral_exp_smul f y).symm
  have H := congrFun (fourier_gaussian_pi' hA B) y
  change 𝓕 f y = _ at H
  rw [hfint,H,mul_assoc,← Complex.exp_add]

private noncomputable def gauss (A B C : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*A*x^2+2*(Real.pi:ℂ)*B*x+C)

private noncomputable def chirp (r : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*Complex.I*(r:ℂ)*x^2)*f x

private noncomputable def phaseMomentum (r : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  𝓕 (chirp r (fun x => 𝓕 f (-x)))

private theorem gauss_chirp (r : ℝ) (A B C : ℂ) :
    chirp r (gauss A B C) = gauss (A+Complex.I*(r:ℂ)) B C := by
  funext x
  unfold chirp gauss
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem gauss_scale (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x => c*f x) y = c*𝓕 f y := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

private theorem gauss_width {A : ℂ} (hA : 0 < A.re) (r : ℝ) :
    0 < (A⁻¹+Complex.I*(r:ℂ)).re := by
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.inv_re]
  exact div_pos hA (Complex.normSq_pos.mpr (by intro h; simp [h] at hA))

private theorem gauss_F_minus (A B C : ℂ) (hA : 0 < A.re) :
    𝓕 (gauss A B C) = fun y =>
      (1 / A^(1/2:ℂ))*gauss A⁻¹ (-Complex.I*B/A) (C+(Real.pi:ℂ)*B^2/A) y := by
  funext y
  have H := oscillator_fourier_gaussian A B C hA y
  change 𝓕 (gauss A B C) y = _ at H
  rw [H]
  unfold gauss
  congr 2
  have ha : A ≠ 0 := by intro h; simp [h] at hA
  field_simp [ha]
  simp only [mul_add,mul_assoc]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem gauss_F_plus (A B C : ℂ) (hA : 0 < A.re) :
    (fun y : ℝ => 𝓕 (gauss A B C) (-y)) = fun y =>
      (1 / A^(1/2:ℂ))*gauss A⁻¹ (Complex.I*B/A) (C+(Real.pi:ℂ)*B^2/A) y := by
  funext y
  rw [gauss_F_minus A B C hA]
  unfold gauss
  simp only [Complex.ofReal_neg]
  congr 2
  ring

theorem oscillator_gaussian_momentum (r : ℝ) (A B C : ℂ) (hA : 0 < A.re) :
    let Q := A⁻¹+Complex.I*(r:ℂ)
    phaseMomentum r (gauss A B C) = fun y =>
      (1/A^(1/2:ℂ))*(1/Q^(1/2:ℂ)) *
        gauss Q⁻¹ (-Complex.I*(Complex.I*B/A)/Q)
          (C+(Real.pi:ℂ)*B^2/A+(Real.pi:ℂ)*(Complex.I*B/A)^2/Q) y := by
  intro Q
  unfold phaseMomentum
  rw [gauss_F_plus _ _ _ hA]
  let f := gauss A⁻¹ (Complex.I*B/A) (C+(Real.pi:ℂ)*B^2/A)
  have he : chirp r (fun y => (1 / A^(1/2:ℂ))*f y) =
      fun y => (1 / A^(1/2:ℂ))*chirp r f y := by
    funext y
    unfold chirp
    ring
  change 𝓕 (chirp r (fun y => (1 / A^(1/2:ℂ))*f y)) = _
  rw [he]
  funext y
  rw [gauss_scale]
  have hr : chirp r f = gauss Q (Complex.I*B/A) (C+(Real.pi:ℂ)*B^2/A) := gauss_chirp _ _ _ _
  rw [hr,gauss_F_minus _ _ _ (gauss_width hA r),mul_assoc]

private theorem chirp_scale (r : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    chirp r (fun x => c*f x) = fun x => c*chirp r f x := by
  funext x
  unfold chirp
  ring

private theorem phaseMomentum_scale (r : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    phaseMomentum r (fun x => c*f x) = fun x => c*phaseMomentum r f x := by
  unfold phaseMomentum
  have H : (fun x : ℝ => 𝓕 (fun y => c*f y) (-x)) = (fun x : ℝ => c*𝓕 f (-x)) := by
    funext x
    exact gauss_scale c f (-x)
  rw [H,chirp_scale]
  funext x
  exact gauss_scale _ _ _

open Complex

theorem oscillator_gaussian_three_chirps (r : ℝ) (B C : ℂ) :
    let p : ℂ := 1+I*(r:ℂ)
    let m : ℂ := 1-I*(r:ℂ)
    phaseMomentum r (chirp (2*r/(1+r^2)) (phaseMomentum r (gauss 1 B C))) =
      fun x => ((1/p^(1/2:ℂ))*(1/(m⁻¹)^(1/2:ℂ))) *
        gauss 1 (B*m/p) (C+2*(Real.pi:ℂ)*B^2*(I*(r:ℂ))/p^2) x := by
  intro p m
  have hp' : p.re = 1 := by simp [p,mul_re]
  have hm' : m.re = 1 := by simp [m,mul_re]
  have hp : p ≠ 0 := by intro h; rw [h] at hp'; norm_num at hp'
  have hm : m ≠ 0 := by intro h; rw [h] at hm'; norm_num at hm'
  have hmI : m+I*(r:ℂ) = 1 := by unfold m; ring
  let v : ℝ := 2*r/(1+r^2)
  have he : p⁻¹+I*(v:ℂ) = m⁻¹ := by
    have H : p*m = (↑(1+r^2:ℝ):ℂ) := by
      unfold p m
      push_cast
      ring_nf
      simp [Complex.I_sq]
    have hn : (↑(1+r^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have H' : (↑(1+r^2:ℝ):ℂ) = p*m := H.symm
    unfold v
    push_cast
    rw [show (1+(r:ℂ)^2) = p*m by simpa using H']
    field_simp [hp,hm]
    unfold p m
    ring
  let B₁ := B/p
  let C₁ := C+(Real.pi:ℂ)*B^2*(1-p⁻¹)
  have F₁ : phaseMomentum r (gauss 1 B C) = fun x =>
      (1/p^(1/2:ℂ))*gauss p⁻¹ B₁ C₁ x := by
    rw [oscillator_gaussian_momentum _ _ _ _ (by norm_num)]
    simp only [inv_one]
    change (fun y => (1 / (1:ℂ)^(1/2:ℂ))*(1/p^(1/2:ℂ)) *
      gauss p⁻¹ (-I*(I*B/1)/p)
        (C+(Real.pi:ℂ)*B^2/1+(Real.pi:ℂ)*(I*B/1)^2/p) y) = _
    have hb : -I*(I*B/1)/p = B₁ := by
      unfold B₁
      simp only [div_one]
      rw [← mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul]
    have hc : C+(Real.pi:ℂ)*B^2/1+(Real.pi:ℂ)*(I*B/1)^2/p = C₁ := by
      unfold C₁
      simp only [div_one,mul_pow,I_sq,neg_one_mul]
      ring
    rw [hb,hc]
    simp
  have hwidth : 0 < (m⁻¹).re := by
    rw [Complex.inv_re,hm']
    exact div_pos zero_lt_one (Complex.normSq_pos.mpr hm)
  rw [F₁,chirp_scale,gauss_chirp,he,phaseMomentum_scale,
    oscillator_gaussian_momentum r _ _ _ hwidth]
  have HQ : (m⁻¹)⁻¹+I*(r:ℂ) = 1 := by rw [inv_inv,hmI]
  change (fun x => (1/p^(1/2:ℂ))*((1/(m⁻¹)^(1/2:ℂ))*
    (1/((m⁻¹)⁻¹+I*(r:ℂ))^(1/2:ℂ)) *
      gauss ((m⁻¹)⁻¹+I*(r:ℂ))⁻¹ (-I*(I*B₁/m⁻¹)/((m⁻¹)⁻¹+I*(r:ℂ)))
        (C₁+(Real.pi:ℂ)*B₁^2/m⁻¹+
          (Real.pi:ℂ)*(I*B₁/m⁻¹)^2/((m⁻¹)⁻¹+I*(r:ℂ))) x)) = _
  rw [HQ]
  have hb : -I*(I*B₁/m⁻¹)/1 = B*m/p := by
    unfold B₁
    simp only [div_one,div_inv_eq_mul]
    calc
      _ = ((-I*I)*B)*m/p := by ring
      _ = _ := by rw [neg_mul,I_mul_I,neg_neg,one_mul]
  have hc : C₁+(Real.pi:ℂ)*B₁^2/m⁻¹+(Real.pi:ℂ)*(I*B₁/m⁻¹)^2/1 =
      C+2*(Real.pi:ℂ)*B^2*(I*(r:ℂ))/p^2 := by
    unfold C₁ B₁
    simp only [div_one,div_inv_eq_mul,mul_pow,I_sq,neg_one_mul]
    field_simp [hp]
    unfold p m
    ring
  rw [hb,hc]
  simp [mul_assoc]

theorem oscillator_momentum_half_phase (t : ℝ) (ht : |t| ≤ Real.pi/2) :
    let r := Real.tan (t/2)
    let p : ℂ := 1+I*(r:ℂ)
    let m : ℂ := 1-I*(r:ℂ)
    (1/p^(1/2:ℂ))*(1/(m⁻¹)^(1/2:ℂ)) =
      Complex.exp (-(t:ℂ)*I/2) := by
  intro r p m
  have ht' := abs_le.mp ht
  have hl : -(Real.pi/2) < t/2 := by linarith [Real.pi_pos,ht'.1]
  have hu : t/2 < Real.pi/2 := by linarith [Real.pi_pos,ht'.2]
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo ⟨hl,hu⟩
  have hpre : p.re = 1 := by simp [p,Complex.mul_re]
  have hmre : m.re = 1 := by simp [m,Complex.mul_re]
  have hpn : p ≠ 0 := by intro h; rw [h] at hpre; norm_num at hpre
  have hmn : m ≠ 0 := by intro h; rw [h] at hmre; norm_num at hmre
  have hpa : p.arg ≠ Real.pi := by intro h; have h' := (Complex.arg_eq_pi_iff.mp h).1; linarith
  have hma : m.arg ≠ Real.pi := by intro h; have h' := (Complex.arg_eq_pi_iff.mp h).1; linarith
  have hm : m = starRingEnd ℂ p := by simp [m,p]; ring
  have hpolar : p = (↑((Real.cos (t/2))⁻¹):ℂ)*Complex.exp ((↑(t/2):ℂ)*I) := by
    unfold p r
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    have he : (↑((Real.cos (t/2))⁻¹):ℂ)*
          ((Real.cos (t/2):ℂ)+(Real.sin (t/2):ℂ)*I) =
        (↑((Real.cos (t/2))⁻¹*Real.cos (t/2)):ℂ)+
          (↑((Real.cos (t/2))⁻¹*Real.sin (t/2)):ℂ)*I := by
      push_cast
      ring
    rw [he,inv_mul_cancel₀ hc.ne',Complex.ofReal_one,Real.tan_eq_sin_div_cos]
    congr 1
    rw [div_eq_mul_inv,mul_comm (Real.sin (t/2)),mul_comm I]
  have harg : p.arg = t/2 := by
    rw [hpolar,Complex.arg_real_mul _ (inv_pos.mpr hc),Complex.arg_exp_mul_I]
    rw [toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  simp only [one_div]
  rw [Complex.cpow_def_of_ne_zero hpn,
    Complex.cpow_def_of_ne_zero (inv_ne_zero hmn),← Complex.exp_neg,← Complex.exp_neg,
    ← Complex.exp_add,Complex.log_inv _ hma,hm,Complex.log_conj p hpa]
  congr 1
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im]
    <;> ring
  · simp [Complex.mul_re,Complex.mul_im,Complex.log_im,harg] <;> ring

theorem oscillator_tangent_half_sine (t : ℝ) (ht : |t| ≤ Real.pi/2) :
    Real.sin t = 2*Real.tan (t/2)/(1+(Real.tan (t/2))^2) := by
  have ht' := abs_le.mp ht
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos,ht'.1],by linarith [Real.pi_pos,ht'.2]⟩
  conv_lhs => rw [show t = 2*(t/2) by ring,Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos]
  have H := Real.sin_sq_add_cos_sq (t/2)
  field_simp [hc.ne']
  nlinarith [congrArg (fun y : ℝ => y*(2*Real.sin (t/2)*Real.cos (t/2))) H]

private theorem oscillator_tangent_half_ratio (t : ℝ) (ht : |t| ≤ Real.pi/2) :
    let r := Real.tan (t/2)
    (1-I*(r:ℂ))/(1+I*(r:ℂ)) = Complex.exp (-(t:ℂ)*I) := by
  intro r
  have ht' := abs_le.mp ht
  have hc : 0 < Real.cos (t/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos,ht'.1],by linarith [Real.pi_pos,ht'.2]⟩
  let cos : ℂ := ↑(Real.cos (t/2))
  let sin : ℂ := ↑(Real.sin (t/2))
  have hcos : cos ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hexp : Complex.exp ((↑(t/2):ℂ)*I) = cos+sin*I := by
    rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have hneg : Complex.exp (-(↑(t/2):ℂ)*I) = cos-sin*I := by
    have H := congrArg (starRingEnd ℂ) hexp
    have hp : starRingEnd ℂ (↑(t/2):ℂ) = ↑(t/2) := Complex.conj_ofReal _
    have hcos' : starRingEnd ℂ cos = cos := Complex.conj_ofReal _
    have hsin' : starRingEnd ℂ sin = sin := Complex.conj_ofReal _
    rw [map_add,map_mul,hsin',hcos',Complex.conj_I,← Complex.exp_conj,map_mul,hp,Complex.conj_I] at H
    simpa only [mul_neg,neg_mul,sub_eq_add_neg] using H
  have hr : (r:ℂ) = sin/cos := by simp only [r,Real.tan_eq_sin_div_cos,Complex.ofReal_div,cos,sin]
  rw [hr]
  have hp : 1+I*(sin/cos) = Complex.exp ((↑(t/2):ℂ)*I)/cos := by rw [hexp]; field_simp <;> ring
  have hm : 1-I*(sin/cos) = Complex.exp (-(↑(t/2):ℂ)*I)/cos := by rw [hneg]; field_simp <;> ring
  rw [hp,hm,div_div_div_cancel_right₀ hcos,← Complex.exp_sub]
  congr 1
  push_cast
  ring

private noncomputable def generator (s : ℂ) : ℝ → ℂ :=
  gauss 1 (s/(Real.sqrt Real.pi:ℂ)) (-s^2/2)

theorem oscillator_three_chirps_on_generating_function (t : ℝ) (ht : |t| ≤ Real.pi/2) (s : ℂ) :
    phaseMomentum (Real.tan (t/2))
      (chirp (Real.sin t) (phaseMomentum (Real.tan (t/2)) (generator s))) =
    fun x => Complex.exp (-(t:ℂ)*I/2) * generator (Complex.exp (-(t:ℂ)*I)*s) x := by
  let r := Real.tan (t/2)
  let p : ℂ := 1+I*(r:ℂ)
  let m : ℂ := 1-I*(r:ℂ)
  let u := Complex.exp (-(t:ℂ)*I)
  have he : m/p = u := oscillator_tangent_half_ratio t ht
  have hp : p ≠ 0 := by
    have H : p.re = 1 := by simp [p,mul_re]
    intro h
    rw [h] at H
    norm_num at H
  have hpi : (Real.sqrt Real.pi:ℂ)^2 = (Real.pi:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hpi' : (Real.sqrt Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hb : (s/(Real.sqrt Real.pi:ℂ))*m/p = (u*s)/(Real.sqrt Real.pi:ℂ) := by rw [← he]; ring
  have hc : -s^2/2+2*(Real.pi:ℂ)*(s/(Real.sqrt Real.pi:ℂ))^2*(I*(r:ℂ))/p^2 =
      -(u*s)^2/2 := by
    rw [← he,div_pow, hpi]
    field_simp [Real.pi_ne_zero,hp,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    unfold p m
    ring
  unfold generator
  rw [oscillator_tangent_half_sine t ht,oscillator_gaussian_three_chirps]
  change (fun x => ((1/p^(1/2:ℂ))*(1/(m⁻¹)^(1/2:ℂ))) *
      gauss 1 ((s/(Real.sqrt Real.pi:ℂ))*m/p)
        (-s^2/2+2*(Real.pi:ℂ)*(s/(Real.sqrt Real.pi:ℂ))^2*(I*(r:ℂ))/p^2) x) =
    (fun x => Complex.exp (-(t:ℂ)*I/2) *
      gauss 1 ((u*s)/(Real.sqrt Real.pi:ℂ)) (-(u*s)^2/2) x)
  rw [hb,hc]
  exact congrArg (fun c : ℂ => fun x => c*gauss 1 ((u*s)/(Real.sqrt Real.pi:ℂ)) (-(u*s)^2/2) x)
    (oscillator_momentum_half_phase t ht)

theorem oscillator_gaussian_uniform_envelope {a b d : ℂ} {u L : ℝ} (hu : 0 < u)
    (ha : u ≤ a.re) (hb : ‖b‖ ≤ L) (hd : ‖d‖ ≤ L) (x : ℝ) :
    ‖Complex.exp (-(a*(x:ℂ)^2)+b*x+d)‖ ≤
      Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2) := by
  have hre : (-(a*(x:ℂ)^2)+b*x+d).re = -a.re*x^2+b.re*x+d.re := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    ring
  have hL : 0 ≤ L := (norm_nonneg b).trans hb
  have hlinear : b.re*x ≤ L*|x| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (abs_nonneg _))
  have hy : L*|x| ≤ u/2*x^2+L^2/(2*u) := by
    have H : 0 ≤ (u*|x|-L)^2 := sq_nonneg _
    have H' : (u*|x|-L)^2 = u^2*x^2-2*u*L*|x|+L^2 := by
      rw [show (u*|x|-L)^2 = u^2*(|x|)^2-2*u*L*|x|+L^2 by ring,sq_abs]
    rw [H'] at H
    apply (mul_le_mul_iff_right₀ (show 0 < 2*u by positivity)).1
    field_simp [hu.ne']
    nlinarith
  rw [Complex.norm_exp,← Real.exp_add,hre]
  apply Real.exp_le_exp.mpr
  have ham := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have hdm := (Complex.re_le_norm _).trans hd
  linarith


private theorem circle_coefficient_integrable (k : ℕ) (u : ℝ → ℂ) (hu : Continuous u)
    (hu₁ : ∀ x, ‖u x‖ = 1) (A B C α : ℂ) (hA : 0 < A.re) :
    Integrable (fun p : ℝ×ℝ =>
      u p.1*(deriv (circleMap 0 1) p.2 *
        ((1/(circleMap 0 1 p.2)^(k+1))*
          (α*gauss A (B*circleMap 0 1 p.2) (C*(circleMap 0 1 p.2)^2) p.1))))
      (volume.prod (volume.restrict (Set.Icc 0 (2*Real.pi)))) := by
  let L : ℝ := max ‖B‖ ‖C‖
  let a := (Real.pi:ℂ)*A
  have ha : a.re = Real.pi*A.re := by simp [a,Complex.mul_re]
  have hapos : 0 < a.re := by rw [ha]; positivity
  let L' := max ‖2*(Real.pi:ℂ)*B‖ L
  let K := ‖α‖*Real.exp (L'+L'^2/(2*a.re))
  let G (x : ℝ) := K*Real.exp (-(a.re/2)*x^2)
  have Gint : Integrable G := (integrable_exp_neg_mul_sq (by positivity : 0 < a.re/2)).const_mul _
  have Jint : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Set.Icc 0 (2*Real.pi))) := by
    exact integrableOn_const (measure_Icc_lt_top.ne)
  apply (Gint.mul_prod Jint).mono'
  · simp_rw [deriv_circleMap]
    have hn (t : ℝ) : (circleMap 0 1 t)^(k+1) ≠ 0 :=
      pow_ne_zero _ (by
        intro he
        have hn := norm_circleMap_zero 1 t
        rw [he,norm_zero, abs_one] at hn
        norm_num at hn)
    have hcont : Continuous fun p : ℝ×ℝ =>
      u p.1 * (circleMap 0 1 p.2*I *
        (1 / circleMap 0 1 p.2^(k+1) *
          (α * gauss A (B*circleMap 0 1 p.2) (C*(circleMap 0 1 p.2)^2) p.1))) := by
      unfold gauss
      have hc : Continuous (circleMap 0 1) := continuous_circleMap _ _
      have hden : Continuous (fun p : ℝ×ℝ => (circleMap 0 1 p.2)^(k+1)) :=
        (hc.comp continuous_snd).pow (k+1)
      have hd : Continuous (fun p : ℝ×ℝ => (1:ℂ)/(circleMap 0 1 p.2)^(k+1)) :=
        (continuous_const : Continuous (fun _ : ℝ×ℝ => (1:ℂ))).div hden (fun p => hn p.2)
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [] with p
    have hc : ‖circleMap 0 1 p.2‖ = 1 := by rw [norm_circleMap_zero,abs_one]
    rw [deriv_circleMap]
    simp only [norm_mul,hu₁,norm_div,norm_pow,hc,norm_one,norm_I,one_mul,one_pow,div_one,mul_one]
    have hB : ‖2*(Real.pi:ℂ)*B*circleMap 0 1 p.2‖ ≤ L' := by
      rw [norm_mul,hc,mul_one]
      exact le_max_left _ _
    have hC : ‖C*(circleMap 0 1 p.2)^2‖ ≤ L' := by
      rw [norm_mul,norm_pow,hc,one_pow,mul_one]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have H := oscillator_gaussian_uniform_envelope hapos le_rfl hB hC p.1
    unfold gauss
    rw [show -(Real.pi:ℂ)*A*(p.1:ℂ)^2+2*(Real.pi:ℂ)*(B*circleMap 0 1 p.2)*p.1+
          C*circleMap 0 1 p.2^2 =
        -(a*(p.1:ℂ)^2)+(2*(Real.pi:ℂ)*B*circleMap 0 1 p.2)*p.1+
          C*circleMap 0 1 p.2^2 by unfold a; ring]
    simpa only [G,K,mul_assoc,mul_one] using mul_le_mul_of_nonneg_left H (norm_nonneg α)

private theorem fourier_coefficients (k : ℕ) (A B C α : ℂ) (hA : 0 < A.re) (y : ℝ) :
    𝓕 (fun x => iteratedDeriv k (fun z : ℂ => α*gauss A (B*z) (C*z^2) x) 0) y =
      iteratedDeriv k (fun z : ℂ => α*(1/A^(1/2:ℂ))*
        gauss A⁻¹ ((-I*B/A)*z) ((C+(Real.pi:ℂ)*B^2/A)*z^2) y) 0 := by
  let G (x : ℝ) (z : ℂ) := α*gauss A (B*z) (C*z^2) x
  let u := fun x : ℝ => Complex.exp ((↑(-2*Real.pi*x*y):ℂ)*I)
  have hG (x : ℝ) : Differentiable ℂ (G x) := by unfold G gauss; fun_prop
  have hu : Continuous u := by unfold u; fun_prop
  have hu₁ (x : ℝ) : ‖u x‖ = 1 := by simp [u, Complex.norm_exp, Complex.mul_re]
  have hF (z : ℂ) : (∫ x, u x*G x z) =
      α*(1/A^(1/2:ℂ))*gauss A⁻¹ ((-I*B/A)*z) ((C+(Real.pi:ℂ)*B^2/A)*z^2) y := by
    change (∫ x, u x*(α*gauss A (B*z) (C*z^2) x)) = _
    have H := gauss_F_minus A (B*z) (C*z^2) hA
    have E := congrFun H y
    rw [show (fun x => u x*(α*gauss A (B*z) (C*z^2) x)) =
        (fun x => α*(u x*gauss A (B*z) (C*z^2) x)) by funext x; ring,integral_const_mul]
    have EF : (∫ x, u x*gauss A (B*z) (C*z^2) x) = 𝓕 (gauss A (B*z) (C*z^2)) y := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      rfl
    rw [EF,E, mul_assoc]
    congr 2 <;> ring
  have hd : Differentiable ℂ (fun z => ∫ x, u x*G x z) := by
    simp_rw [hF]
    unfold gauss
    fun_prop
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, u x*iteratedDeriv k (G x) 0) = _
  rw [qht_cauchy_interchange k u G hG hd (circle_coefficient_integrable k u hu hu₁ A B C α hA)]
  simp_rw [hF]

private structure GaussianShape where
  A : ℂ
  B : ℂ
  C : ℂ
  scale : ℂ
  pos : 0 < A.re

private noncomputable def GaussianShape.eval (g : GaussianShape) (s : ℂ) (x : ℝ) : ℂ :=
  g.scale*gauss g.A (g.B*s) (g.C*s^2) x

private noncomputable def GaussianShape.coeff (g : GaussianShape) (k : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv k (fun s : ℂ => g.eval s x) 0

private noncomputable def GaussianShape.F (g : GaussianShape) (sgn : ℂ) : GaussianShape :=
  ⟨g.A⁻¹, sgn*(-I*g.B/g.A), g.C+(Real.pi:ℂ)*g.B^2/g.A,
    g.scale*(1/g.A^(1/2:ℂ)), by
      rw [Complex.inv_re]
      exact div_pos g.pos (Complex.normSq_pos.mpr (by
        intro h
        have := g.pos
        simp [h] at this))⟩

private noncomputable def GaussianShape.shift (g : GaussianShape) (r : ℝ) : GaussianShape :=
  ⟨g.A+I*(r:ℂ),g.B,g.C,g.scale,by
    simp only [Complex.add_re, mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_zero,add_zero]
    exact g.pos⟩

private theorem GaussianShape.coeff_F (g : GaussianShape) (k : ℕ) (y : ℝ) :
    𝓕 (g.coeff k) y = (g.F 1).coeff k y := by
  unfold GaussianShape.coeff GaussianShape.eval GaussianShape.F
  simp only [one_mul]
  exact fourier_coefficients k g.A g.B g.C g.scale g.pos y

private theorem GaussianShape.coeff_Finv (g : GaussianShape) (k : ℕ) (y : ℝ) :
    𝓕 (g.coeff k) (-y) = (g.F (-1)).coeff k y := by
  rw [g.coeff_F]
  unfold GaussianShape.coeff
  congr 1
  funext s
  unfold GaussianShape.eval GaussianShape.F gauss
  congr 2
  push_cast
  ring

private theorem GaussianShape.coeff_chirp (g : GaussianShape) (k : ℕ) (r : ℝ) (x : ℝ) :
    chirp r (g.coeff k) x = (g.shift r).coeff k x := by
  unfold chirp GaussianShape.coeff
  rw [← iteratedDeriv_const_mul_field]
  congr 1
  funext s
  unfold GaussianShape.eval GaussianShape.shift gauss
  rw [show (Complex.exp (-(Real.pi:ℂ)*I*(r:ℂ)*x^2))*
        (g.scale*Complex.exp (-(Real.pi:ℂ)*g.A*x^2+2*(Real.pi:ℂ)*(g.B*s)*x+g.C*s^2)) =
        g.scale*(Complex.exp (-(Real.pi:ℂ)*I*(r:ℂ)*x^2)*
          Complex.exp (-(Real.pi:ℂ)*g.A*x^2+2*(Real.pi:ℂ)*(g.B*s)*x+g.C*s^2)) by ring,
      ← Complex.exp_add]
  congr 2
  ring

private theorem GaussianShape.eval_F (g : GaussianShape) (s : ℂ) (y : ℝ) :
    𝓕 (g.eval s) y = (g.F 1).eval s y := by
  unfold GaussianShape.F GaussianShape.eval
  rw [gauss_scale,gauss_F_minus _ _ _ g.pos]
  simp only [one_mul,mul_assoc]
  congr 2 <;> ring

private theorem GaussianShape.eval_Finv (g : GaussianShape) (s : ℂ) (y : ℝ) :
    𝓕 (g.eval s) (-y) = (g.F (-1)).eval s y := by
  rw [g.eval_F]
  unfold GaussianShape.eval GaussianShape.F gauss
  congr 2
  push_cast
  ring

private theorem GaussianShape.eval_chirp (g : GaussianShape) (s : ℂ) (r : ℝ) (x : ℝ) :
    chirp r (g.eval s) x = (g.shift r).eval s x := by
  change chirp r (fun x => g.scale*gauss g.A (g.B*s) (g.C*s^2) x) x = _
  rw [chirp_scale,gauss_chirp]
  rfl

private noncomputable def startShape : GaussianShape :=
  ⟨1,1/(Real.sqrt Real.pi:ℂ),-1/2,1,by norm_num⟩

private theorem start_eval (s : ℂ) : startShape.eval s = generator s := by
  funext x
  simp [GaussianShape.eval,startShape,generator,div_eq_mul_inv,mul_comm,
    show -(1:ℂ)/2*s^2 = -s^2/2 by ring]

private noncomputable def GaussianShape.momentum (g : GaussianShape) (r : ℝ) : GaussianShape :=
  (((g.F (-1)).shift r).F 1)

private theorem GaussianShape.momentum_eval (g : GaussianShape) (r : ℝ) (s : ℂ) :
    phaseMomentum r (g.eval s) = (g.momentum r).eval s := by
  unfold phaseMomentum GaussianShape.momentum
  simp_rw [g.eval_Finv]
  have H : chirp r ((g.F (-1)).eval s) = ((g.F (-1)).shift r).eval s :=
    funext ((g.F (-1)).eval_chirp s r)
  rw [H]
  exact funext (((g.F (-1)).shift r).eval_F s)

private noncomputable def endShape (t : ℝ) : GaussianShape :=
  (((startShape.momentum (Real.tan (t/2))).shift (Real.sin t)).momentum (Real.tan (t/2)))

private theorem end_eval (t : ℝ) (ht : |t| ≤ Real.pi/2) (s : ℂ) :
    (endShape t).eval s =
      fun x => Complex.exp (-(t:ℂ)*I/2) *
        startShape.eval (Complex.exp (-(t:ℂ)*I)*s) x := by
  unfold endShape
  rw [← GaussianShape.momentum_eval]
  rw [← funext (GaussianShape.eval_chirp _ _ _)]
  rw [← GaussianShape.momentum_eval]
  simp only [start_eval]
  exact oscillator_three_chirps_on_generating_function t ht s

private theorem end_coeff (t : ℝ) (ht : |t| ≤ Real.pi/2) (k : ℕ) (x : ℝ) :
    (endShape t).coeff k x =
      Complex.exp (-((k:ℝ)+1/2:ℝ)*t*I) * startShape.coeff k x := by
  unfold GaussianShape.coeff
  have H (s : ℂ) := congrFun (end_eval t ht s) x
  simp_rw [H]
  rw [iteratedDeriv_const_mul_field]
  have hd : ContDiff ℂ k (fun s : ℂ => startShape.eval s x) := by
    unfold GaussianShape.eval gauss
    fun_prop
  have E := congrFun (iteratedDeriv_comp_const_mul hd (Complex.exp (-(t:ℂ)*I))) 0
  rw [E]
  simp only [mul_zero, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem oscillator_gaussian_derivative_envelope {a b d : ℂ} {u L : ℝ} (hu : 0 < u)
    (ha : u ≤ a.re) (hb : ‖b‖ ≤ L) (hd : ‖d‖ ≤ L) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun z : ℂ => Complex.exp (-(a*(x:ℂ)^2)+b*x*z+d*z^2)) 0 /
      (Real.sqrt (k.factorial:ℝ):ℂ)‖ ≤
      Real.sqrt (k.factorial:ℝ)*Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2) := by
  let G (z : ℂ) := Complex.exp (-(a*(x:ℂ)^2)+b*x*z+d*z^2)
  let C := Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2)
  have hc : Differentiable ℂ G := by dsimp [G]; fun_prop
  have H (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) 1) :
      ‖G z‖ ≤ C := by
    have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    have hb' : ‖b*z‖ ≤ L := by simpa [norm_mul,hz'] using hb
    have hd' : ‖d*z^2‖ ≤ L := by simpa [norm_mul,norm_pow,hz'] using hd
    have he := oscillator_gaussian_uniform_envelope hu ha hb' hd' x
    unfold G C
    rw [show -(a*(x:ℂ)^2)+b*x*z+d*z^2 = -(a*(x:ℂ)^2)+(b*z)*x+d*z^2 by ring]
    exact he
  have hnum := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ) < 1) hc.diffContOnCl H
  simp only [one_pow,div_one] at hnum
  have hfact : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [mul_assoc (Real.sqrt (k.factorial:ℝ))]
  change ‖iteratedDeriv k G 0 / (Real.sqrt (k.factorial:ℝ):ℂ)‖ ≤ Real.sqrt (k.factorial:ℝ)*C
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hfact)).2
  calc
    _ ≤ (k.factorial:ℝ)*C := hnum
    _ = _ := by
      rw [mul_right_comm,← pow_two,Real.sq_sqrt hfact.le]

private noncomputable def GaussianShape.wave (g : GaussianShape) (k : ℕ) (x : ℝ) : ℂ :=
  (((2:ℝ)^(1/4:ℝ):ℝ):ℂ)*g.coeff k x / (Real.sqrt (k.factorial:ℝ):ℂ)

private theorem GaussianShape.wave_F (g : GaussianShape) (k : ℕ) (y : ℝ) :
    𝓕 (g.wave k) y = (g.F 1).wave k y := by
  have H (g : GaussianShape) : g.wave k =
      fun x => (((((2:ℝ)^(1/4:ℝ):ℝ):ℂ))/(Real.sqrt (k.factorial:ℝ):ℂ))*g.coeff k x := by
    funext x
    unfold GaussianShape.wave
    ring
  rw [H,H,gauss_scale,g.coeff_F]

private theorem GaussianShape.wave_Finv (g : GaussianShape) (k : ℕ) (y : ℝ) :
    𝓕 (g.wave k) (-y) = (g.F (-1)).wave k y := by
  have H (g : GaussianShape) : g.wave k =
      fun x => (((((2:ℝ)^(1/4:ℝ):ℝ):ℂ))/(Real.sqrt (k.factorial:ℝ):ℂ))*g.coeff k x := by
    funext x
    unfold GaussianShape.wave
    ring
  rw [H,H,gauss_scale,g.coeff_Finv]

private theorem GaussianShape.wave_chirp (g : GaussianShape) (k : ℕ) (r : ℝ) (x : ℝ) :
    chirp r (g.wave k) x = (g.shift r).wave k x := by
  have H := g.coeff_chirp k r x
  unfold chirp at H ⊢
  unfold GaussianShape.wave
  rw [← H]
  ring

private theorem GaussianShape.wave_end (t : ℝ) (ht : |t| ≤ Real.pi/2) (k : ℕ) (x : ℝ) :
    (endShape t).wave k x = Complex.exp (-((k:ℝ)+1/2:ℝ)*t*I)*startShape.wave k x := by
  unfold GaussianShape.wave
  rw [end_coeff t ht]
  ring

private theorem GaussianShape.coeff_continuous (g : GaussianShape) (k : ℕ) :
    Continuous (g.coeff k) := by
  have E (x : ℝ) :
      g.coeff k x =
        g.scale * Complex.exp (-(Real.pi:ℂ)*g.A*x^2) *
          iteratedDeriv k (fun z : ℂ => Complex.exp (2*(Real.pi:ℂ)*g.B*x*z+g.C*z^2)) 0 := by
    unfold GaussianShape.coeff GaussianShape.eval gauss
    have H (z : ℂ) : g.scale*
        Complex.exp (-(Real.pi:ℂ)*g.A*x^2+2*(Real.pi:ℂ)*(g.B*z)*x+g.C*z^2) =
      (g.scale*Complex.exp (-(Real.pi:ℂ)*g.A*x^2)) *
        Complex.exp (2*(Real.pi:ℂ)*g.B*x*z+g.C*z^2) := by
      rw [mul_assoc g.scale, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [H,iteratedDeriv_const_mul_field]
  have C : Continuous fun x : ℝ =>
      iteratedDeriv k (fun z : ℂ => Complex.exp (2*(Real.pi:ℂ)*g.B*x*z+g.C*z^2)) 0 := by
    -- Use the norm-convergent finite expression for the k-th derivative of a quadratic exponential.
    apply continuous_iff_continuousAt.mpr
    intro x
    let F (z : ℂ) (x : ℝ) := Complex.exp (2*(Real.pi:ℂ)*g.B*x*z+g.C*z^2)
    change ContinuousAt (fun x : ℝ => iteratedDeriv k (fun z => F z x) 0) x
    have hcont : ∀ j : ℕ, ∃ P : ℂ → ℝ → ℂ,
        Continuous (fun p : ℂ×ℝ => P p.1 p.2) ∧
        ∀ x z, iteratedDeriv j (fun z => F z x) z = P z x := by
      intro j
      have aux : ∀ j : ℕ, ∃ R : ℂ[X][X],
          ∀ x : ℝ, ∀ z : ℂ,
            iteratedDeriv j (fun z => F z x) z =
              ((R.map (Polynomial.evalRingHom (x:ℂ))).eval z)*F z x := by
        intro j
        induction j with
        | zero =>
          refine ⟨1,?_⟩
          intro x z
          simp
        | succ j ih =>
          obtain ⟨R,hR⟩ := ih
          let K : ℂ[X][X] := Polynomial.C (Polynomial.C (2*(Real.pi:ℂ)*g.B)*Polynomial.X) +
            Polynomial.C (Polynomial.C (2*g.C))*Polynomial.X
          refine ⟨R.derivative+R*K,?_⟩
          intro x z
          rw [iteratedDeriv_succ]
          rw [funext (hR x)]
          have hF : HasDerivAt (fun z => F z x)
              ((2*(Real.pi:ℂ)*g.B*x+2*g.C*z)*F z x) z := by
            have H := ((hasDerivAt_id z).const_mul (2*(Real.pi:ℂ)*g.B*x)).add
              (((hasDerivAt_id z).pow 2).const_mul g.C)
            have H' := H.cexp
            unfold F
            have Hd : (fun y : ℂ => Complex.exp
                (((fun y => 2*(Real.pi:ℂ)*g.B*x*id y)+(fun y => g.C*(id^2) y)) y)) =
                (fun y : ℂ => Complex.exp (2*(Real.pi:ℂ)*g.B*x*y+g.C*y^2)) := by rfl
            rw [Hd] at H'
            have hh :
                Complex.exp (((fun y => 2*(Real.pi:ℂ)*g.B*x*id y)+(fun y => g.C*(id^2) y)) z) *
                    (2*(Real.pi:ℂ)*g.B*x*1+g.C*((2:ℕ)*id z^(2-1)*1)) =
                (2*(Real.pi:ℂ)*g.B*x+2*g.C*z)*Complex.exp (2*(Real.pi:ℂ)*g.B*x*z+g.C*z^2) := by
              simp only [Pi.add_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,mul_one,Nat.reduceSub,pow_one]
              ring
            rw [hh] at H'
            exact H'
          have hp := ((R.map (Polynomial.evalRingHom (x:ℂ))).hasDerivAt z).mul hF
          have J := hp.deriv
          change deriv (fun z => ((R.map (Polynomial.evalRingHom (x:ℂ))).eval z)*F z x) z = _ at J
          rw [J]
          simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.eval_add,Polynomial.eval_mul,
            Polynomial.derivative_map]
          unfold K
          simp
          ring
      obtain ⟨R,hR⟩ := aux j
      refine ⟨fun z x => ((R.map (Polynomial.evalRingHom (x:ℂ))).eval z)*F z x,?_,hR⟩
      unfold F
      apply Continuous.mul _ (by fun_prop)
      simp only [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      rw [show (fun p : ℂ×ℝ => Polynomial.eval₂ (Polynomial.evalRingHom (p.2:ℂ)) p.1 R) =
        (fun p : ℂ×ℝ => ∑ j ∈ R.support, (R.coeff j).eval (p.2:ℂ)*p.1^j) by
           funext p; rw [Polynomial.eval₂_eq_sum]; rfl]
      exact continuous_finset_sum _ (fun j _ => ((R.coeff j).continuous.comp
        (continuous_ofReal.comp continuous_snd)).mul (continuous_fst.pow j))
    obtain ⟨P,hP,hE⟩ := hcont k
    simp_rw [hE]
    exact (hP.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [funext E]
  exact (by fun_prop : Continuous (fun x : ℝ => g.scale*Complex.exp (-(Real.pi:ℂ)*g.A*x^2))).mul C

private theorem GaussianShape.wave_continuous (g : GaussianShape) (k : ℕ) :
    Continuous (g.wave k) := by
  unfold GaussianShape.wave
  exact (continuous_const.mul (g.coeff_continuous k)).div_const _

private def halfTime : Set ℝ := Set.Icc (-(Real.pi/2)) (Real.pi/2)

private structure ShapeContinuous (g : ℝ → GaussianShape) : Prop where
  A : ContinuousOn (fun t => (g t).A) halfTime
  B : ContinuousOn (fun t => (g t).B) halfTime
  C : ContinuousOn (fun t => (g t).C) halfTime
  scale : ContinuousOn (fun t => (g t).scale) halfTime

private theorem ShapeContinuous.fourier {g : ℝ → GaussianShape} (hg : ShapeContinuous g)
    (sgn : ℂ) : ShapeContinuous (fun t => (g t).F sgn) := by
  have hA (t : ℝ) : (g t).A ≠ 0 := by
    intro H
    have h := (g t).pos
    simp [H] at h
  have hpow : ContinuousOn (fun t => (g t).A^(1/2:ℂ)) halfTime := by
    intro t ht
    exact (((hg.A t ht).tendsto).cpow continuousWithinAt_const.tendsto (Or.inl (g t).pos))
  refine ⟨hg.A.inv₀ (fun t _ => hA t),
    continuousOn_const.mul ((continuousOn_const.mul hg.B).div hg.A (fun t _ => hA t)),
    hg.C.add (((hg.B.pow 2).const_mul _).div hg.A (fun t _ => hA t)),
    hg.scale.mul (continuousOn_const.div hpow (fun t _ => Complex.cpow_ne_zero_iff.mpr (Or.inl (hA t))))⟩

private theorem ShapeContinuous.shift {g : ℝ → GaussianShape} (hg : ShapeContinuous g)
    {r : ℝ → ℝ} (hr : ContinuousOn r halfTime) : ShapeContinuous (fun t => (g t).shift (r t)) := by
  exact ⟨hg.A.add (continuousOn_const.mul (continuous_ofReal.continuousOn.comp hr (fun _ _ => Set.mem_univ _))),
    hg.B,hg.C,hg.scale⟩

private theorem half_tan : ContinuousOn (fun t : ℝ => Real.tan (t/2)) halfTime := by
  apply Real.continuousOn_tan.comp (continuousOn_id.div_const 2)
  intro t ht
  change Real.cos (t/2) ≠ 0
  exact (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩).ne'

private theorem GaussianShape.uniform_envelope {g : ℝ → GaussianShape} (hg : ShapeContinuous g) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ t ∈ halfTime, ∀ (k : ℕ) (x : ℝ),
      ‖(g t).wave k x‖ ≤ K*Real.sqrt (k.factorial:ℝ)*Real.exp (-c*x^2) := by
  have hcompact : IsCompact halfTime := isCompact_Icc
  have hne : halfTime.Nonempty := ⟨0,by unfold halfTime; constructor <;> linarith [Real.pi_pos]⟩
  let a (t : ℝ) := (Real.pi:ℂ)*(g t).A
  let b (t : ℝ) := 2*(Real.pi:ℂ)*(g t).B
  have ha (t : ℝ) : 0 < (a t).re := by
    have := (g t).pos
    simp [a,Complex.mul_re,Real.pi_pos,this]
  obtain ⟨t₀,ht₀,hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_re.continuousOn.comp (hg.A.const_mul (Real.pi:ℂ)) (fun _ _ => Set.mem_univ _))
  let u := (a t₀).re
  let L (t : ℝ) := max (max ‖b t‖ ‖(g t).C‖) ‖(g t).scale‖
  have hbC : ContinuousOn (fun t => ‖b t‖) halfTime := (hg.B.const_mul (2*(Real.pi:ℂ))).norm
  have hLc : ContinuousOn L halfTime := by
    intro t ht
    exact (continuous_max.continuousAt.comp_continuousWithinAt
      ((continuous_max.continuousAt.comp_continuousWithinAt
        ((hbC t ht).prodMk (hg.C.norm t ht))).prodMk (hg.scale.norm t ht)))
  obtain ⟨t₁,ht₁,hmax⟩ := hcompact.exists_isMaxOn hne hLc
  let R := L t₁
  have hR : 0 ≤ R := (norm_nonneg _).trans (le_max_right _ _)
  let K := ((2:ℝ)^(1/4:ℝ))*(R+1)*Real.exp (R+R^2/(2*u))
  have hu : 0 < u := ha t₀
  refine ⟨K,u/2,by dsimp [K]; positivity,by positivity,?_⟩
  intro t ht k x
  have hb : ‖b t‖ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans (hmax ht))
  have hc : ‖(g t).C‖ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans (hmax ht))
  have hs : ‖(g t).scale‖ ≤ R+1 := ((le_max_right _ _).trans (hmax ht)).trans (by linarith)
  have he := oscillator_gaussian_derivative_envelope hu (hmin ht) hb hc k x
  have H (z : ℂ) : (g t).eval z x =
      (g t).scale*Complex.exp (-(a t*(x:ℂ)^2)+b t*x*z+(g t).C*z^2) := by
    unfold GaussianShape.eval gauss a b
    congr 2
    ring
  unfold GaussianShape.wave GaussianShape.coeff
  simp_rw [H,iteratedDeriv_const_mul_field]
  rw [show ∀ x y z w : ℂ, x*(y*z)/w = (x*y)*(z/w) by intros; ring,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
  calc
    _ ≤ ((2:ℝ)^(1/4:ℝ)*(R+1))*(Real.sqrt (k.factorial:ℝ)*
        Real.exp (R+R^2/(2*u))*Real.exp (-(u/2)*x^2)) := by gcongr
    _ = _ := by unfold K; ring

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership Thm49Primitives Asymptotics Filter

private noncomputable def h (q : ℕ) : ℝ := ((Real.sqrt ((2:ℝ)^q))⁻¹)

private def idx {q : ℕ} (z : Qubits q) : ℤ := (bitsToNat z:ℤ)-(2^(q-1):ℕ)

private noncomputable def sampled (q : ℕ) (f : ℝ → ℂ) : EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun z => (Real.sqrt (h q):ℂ)*f (h q*(idx z:ℝ))

private theorem h_pos (q : ℕ) : 0 < h q := by unfold h; positivity


private theorem scalarGrid_idx {q : ℕ} (z : Qubits q) :
    scalarGrid z = 2*Real.sqrt Real.pi*(h q*(idx z:ℝ)) := by
  unfold scalarGrid idx h
  rw [show bitsValue z = bitsToNat z by rfl]
  push_cast
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

private theorem start_coeff (k : ℕ) (x : ℝ) :
    startShape.coeff k x =
      (Real.exp (-Real.pi*x^2):ℂ) *
        ((((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval (2*Real.sqrt Real.pi*x):ℝ):ℂ) := by
  unfold GaussianShape.coeff
  simp_rw [show ∀ z, startShape.eval z x = generator z x from fun z => congrFun (start_eval z) x]
  let u := 2*Real.sqrt Real.pi*x
  have H (s : ℂ) : generator s x = (Real.exp (-Real.pi*x^2):ℂ) * Complex.exp ((u:ℂ)*s-s^2/2) := by
    unfold generator gauss u
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    have Hs : (Real.sqrt Real.pi:ℂ)^2 = (Real.pi:ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hn : (Real.sqrt Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [← Hs]
    field_simp [hn]
    ring
  simp_rw [H,iteratedDeriv_const_mul_field,qht_generating_derivative]
  simp only [sub_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),div_zero,Complex.exp_zero,mul_one]
  congr 1
  have hh : ((Polynomial.hermite k).map (Int.castRingHom ℝ)).map Complex.ofRealHom =
      (Polynomial.hermite k).map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  rw [← hh]
  have E := Polynomial.eval_map_apply
    (p := ((Polynomial.hermite k).map (Int.castRingHom ℝ))) Complex.ofRealHom u
  change _ * Complex.exp (0 - (0:ℂ)/2) = _
  rw [zero_div,sub_zero,Complex.exp_zero,mul_one]
  exact E

private theorem start_samples (q k : ℕ) :
    sampled q (startShape.wave k) = discreteHermiteKet q k := by
  let M : ℝ := (2:ℝ)^q
  have hM : 0 < M := by dsimp [M]; positivity
  have HC : Real.sqrt (h q) * (2:ℝ)^(1/4:ℝ) = (2/M)^(1/4:ℝ) := by
    change Real.sqrt ((Real.sqrt M)⁻¹) * (2:ℝ)^(1/4:ℝ) = _
    rw [Real.sqrt_inv,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le,
      show (1/2:ℝ)*(1/2:ℝ)=1/4 by norm_num,
      Real.div_rpow (by norm_num : (0:ℝ) ≤ 2) hM.le]
    ring
  ext z
  let x := h q*(idx z:ℝ)
  have he : scalarGrid z = 2*Real.sqrt Real.pi*x := scalarGrid_idx z
  have hExp : -(scalarGrid z)^2/4 = -Real.pi*x^2 := by
    rw [he,mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le]
    ring
  unfold sampled GaussianShape.wave discreteHermiteKet hermiteFn
  change (Real.sqrt (h q):ℂ)*((((2:ℝ)^(1/4:ℝ):ℝ):ℂ)*startShape.coeff k x /
    (Real.sqrt (k.factorial:ℝ):ℂ)) =
    (↑((2/M)^(1/4:ℝ)*Real.exp (-(scalarGrid z)^2/4)*
    (((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval (scalarGrid z) /
      Real.sqrt (k.factorial:ℝ))):ℂ)
  rw [start_coeff,hExp,he]
  have HC' : (Real.sqrt (h q):ℂ) * (((2:ℝ)^(1/4:ℝ):ℝ):ℂ) = (((2/M)^(1/4:ℝ):ℝ):ℂ) := by
    exact_mod_cast HC
  push_cast
  rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc,HC']
  ring

private theorem centered_action (q : ℕ) (f : ℝ → ℂ) (z : Qubits q) (ε : Bool) :
    act (if ε then star (section5_centered_fourier q) else section5_centered_fourier q) (sampled q f) z =
      (Real.sqrt (h q):ℂ) * (h q:ℂ) *
        ∑ y : Qubits q,
          Complex.exp ((↑((if ε then -1 else 1)*2*Real.pi*(h q*(idx y:ℝ))*(h q*(idx z:ℝ))):ℂ)*Complex.I) *
            f (h q*(idx y:ℝ)) := by
  let M : ℝ := (2:ℝ)^q
  have hM : 0 < M := by dsimp [M]; positivity
  have hhs : (h q)^2 = M⁻¹ := by
    unfold h
    rw [inv_pow,Real.sq_sqrt hM.le]
  have hM' : (M:ℂ) = (2:ℂ)^q := by simp [M]
  have hp (z y : Qubits q) :
      2*(Real.pi:ℂ)*Complex.I *
          (((bitsToNat z:ℂ)-((2^(q-1):ℕ):ℂ))*((bitsToNat y:ℂ)-((2^(q-1):ℕ):ℂ)))/(2:ℂ)^q =
        (↑(2*Real.pi*(h q*(idx y:ℝ))*(h q*(idx z:ℝ))):ℂ)*Complex.I := by
    have hhcc : (h q:ℂ)^2 = (M:ℂ)⁻¹ := by exact_mod_cast hhs
    push_cast
    simp only [idx, Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    rw [← hM', div_eq_mul_inv, ← hhcc]
    push_cast
    ring
  change (∑ y : Qubits q, (if ε then star (section5_centered_fourier q) else section5_centered_fourier q) z y *
    ((Real.sqrt (h q):ℂ)*f (h q*(idx y:ℝ)))) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases ε
  · simp only [Bool.false_eq_true,if_false,one_mul,section5_centered_fourier]
    rw [hp z y]
    unfold h
    push_cast
    ring
  · simp only [if_true,Bool.true_eq, Matrix.star_apply,section5_centered_fourier,map_div₀,← Complex.exp_conj]
    rw [hp y z]
    have K : starRingEnd ℂ (Complex.exp ((↑(2*Real.pi*(h q*(idx z:ℝ))*(h q*(idx y:ℝ))):ℂ)*Complex.I)) =
        Complex.exp ((↑(-((2*Real.pi*(h q*(idx y:ℝ))*(h q*(idx z:ℝ))))):ℂ)*Complex.I) := by
      rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
      congr 1
      push_cast
      ring
    change ((starRingEnd ℂ) (Complex.exp ((↑(2*Real.pi*(h q*(idx z:ℝ))*(h q*(idx y:ℝ))):ℂ)*Complex.I) /
      (Real.sqrt ((2:ℕ)^q):ℂ)))*_ = _
    rw [map_div₀,Complex.conj_ofReal,K]
    simp only [neg_one_mul]
    unfold h
    push_cast
    ring

private theorem centered_integer_sum (q : ℕ) (hq : 0 < q) (f : ℤ → ℂ) :
    (∑ z : Qubits q, f (idx z)) =
      (∑ j ∈ Finset.range (2^(q-1)), f j) +
      (∑ j ∈ Finset.range (2^(q-1)), f (-((j:ℤ)+1))) := by
  let n := 2^(q-1)
  have he : 2^q = n+n := by
    change 2^q = 2^(q-1)+2^(q-1)
    nth_rw 1 [show q = (q-1)+1 by omega, pow_succ]
    omega
  let e := (bitsEquivFin q).trans (finCongr he)
  have H := Equiv.sum_comp e (fun j : Fin (n+n) => f ((j:ℤ)-(n:ℤ)))
  have heq (z : Qubits q) : idx z = ((e z).val:ℤ)-(n:ℤ) := by
    simp [e,idx,bitsEquivFin_apply,n]
  simp_rw [heq]
  rw [H,Fin.sum_univ_add]
  have hpos : (∑ j : Fin n, f (((Fin.natAdd n j).val:ℕ)-(n:ℤ))) = ∑ j : Fin n, f (j.val:ℤ) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp [Fin.val_natAdd]
  have hneg : (∑ j : Fin n, f (((Fin.castAdd n j).val:ℕ)-(n:ℤ))) =
      ∑ j : Fin n, f (-((j.val:ℤ)+1)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have H := j.isLt
    simp only [Fin.revPerm_apply,Fin.val_castAdd,Fin.val_rev]
    omega
  rw [hpos,hneg]
  rw [add_comm]
  exact congrArg₂ (·+·)
    (Fin.sum_univ_eq_sum_range (fun j : ℕ => f j) n)
    (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (-((j:ℤ)+1))) n)

private theorem chirp_samples (q : ℕ) (r : ℝ) (f : ℝ → ℂ) :
    act (section5_position_chirp q (-r/4)) (sampled q f) =
      sampled q (fun x => Complex.exp (-(Real.pi:ℂ)*Complex.I*(r:ℂ)*x^2)*f x) := by
  ext z
  have he : scalarGrid z = 2*Real.sqrt Real.pi*(h q*(idx z:ℝ)) := by
    unfold scalarGrid idx h
    rw [show bitsValue z = bitsToNat z by rfl]
    push_cast
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    ring
  change (∑ y : Qubits q, section5_position_chirp q (-r/4) z y *
    ((Real.sqrt (h q):ℂ)*f (h q*(idx y:ℝ)))) =
      (Real.sqrt (h q):ℂ)*
        (Complex.exp (-(Real.pi:ℂ)*Complex.I*(r:ℂ)*(h q*(idx z:ℝ):ℝ)^2)*f (h q*(idx z:ℝ)))
  rw [section5_position_chirp, Finset.sum_eq_single z]
  · rw [Matrix.diagonal_apply_eq,he]
    have H : section5_phase (-r/4*(2*Real.sqrt Real.pi*(h q*(idx z:ℝ)))^2) =
        Complex.exp (-(Real.pi:ℂ)*Complex.I*(r:ℂ)*(h q*(idx z:ℝ):ℝ)^2) := by
      unfold section5_phase
      congr 1
      rw [mul_pow,mul_pow, Real.sq_sqrt Real.pi_pos.le]
      push_cast
      ring
    rw [H]
    ring
  · intro y _ hy
    rw [Matrix.diagonal_apply_ne _ hy.symm, zero_mul]
  · simp

private theorem gaussian_cocompact {g : ℝ → ℂ} {A c H s : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hH : 0 < H)
    (hG : ∀ x : ℝ, ‖g x‖ ≤ A*Real.exp (-c*(s+H*x)^2)) :
    g =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) := by
  let d : ℝ := c*H^2/4
  have hd : 0 < d := by dsimp [d]; positivity
  have hbig : ∀ᶠ x : ℝ in cocompact ℝ, max 1 (2*|s|/H) ≤ |x| := by
    simpa only [Real.norm_eq_abs] using
      (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (max 1 (2*|s|/H))
  apply isBigO_iff.mpr
  refine ⟨A/d,?_⟩
  filter_upwards [hbig] with x hx
  have hx0 : 0 < |x| := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have h1 : 2*|s| ≤ H*|x| :=
    ((div_le_iff₀ hH).mp ((le_max_right _ _).trans hx)).trans_eq (mul_comm _ _)
  have h2 : H*|x|/2 ≤ |s+H*x| := by
    have H' := abs_sub_abs_le_abs_sub (H*x) (-s)
    rw [abs_mul,abs_of_pos hH,abs_neg,sub_neg_eq_add,add_comm (H*x)] at H'
    linarith
  have h3 := mul_self_le_mul_self (show 0 ≤ H*|x|/2 by positivity) h2
  have h4 : d*x^2 ≤ c*(s+H*x)^2 := by
    rw [← pow_two,← pow_two,sq_abs] at h3
    have h3' : (H*|x|/2)^2 = H^2*x^2/4 := by rw [div_pow,mul_pow,sq_abs]; norm_num
    rw [h3'] at h3
    have H'' := mul_le_mul_of_nonneg_left h3 hc.le
    dsimp [d]
    nlinarith
  have he : Real.exp (-d*x^2) ≤ 1/(d*x^2) := by
    have hpos : 0 < d*x^2 := mul_pos hd (sq_pos_of_ne_zero (abs_pos.mp hx0))
    rw [show -d*x^2 = -(d*x^2) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (d*x^2)])
  calc
    ‖g x‖ ≤ A*Real.exp (-c*(s+H*x)^2) := hG x
    _ ≤ A*Real.exp (-d*x^2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA
    _ ≤ A*(1/(d*x^2)) := mul_le_mul_of_nonneg_left he hA
    _ = _ := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),Real.rpow_neg (abs_nonneg _),
        Real.rpow_two,sq_abs]
      ring

private theorem gaussian_summable {g : ℝ → ℂ} {A c H s : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hH : 0 < H)
    (hG : ∀ x : ℝ, ‖g x‖ ≤ A*Real.exp (-c*(s+H*x)^2)) :
    Summable fun j : ℤ => g j := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((gaussian_cocompact hA hc hH hG).comp_tendsto Int.tendsto_coe_cofinite)

private theorem residue (f : ℤ → ℂ) (hf : Summable f) (n : ℕ) :
    (∑' j : ℤ, f j) =
      (∑ j ∈ Finset.range n, f j) +
      (∑ j ∈ Finset.range n, f (-((j:ℤ)+1))) +
      (∑' j : ℕ, f (j+n)) + (∑' j : ℕ, f (-((j:ℤ)+n+1))) := by
  have hp : Summable (fun j : ℕ => f j) := hf.comp_injective Nat.cast_injective
  have hm : Summable (fun j : ℕ => f (-((j:ℤ)+1))) := hf.comp_injective (fun a b H => by omega)
  rw [tsum_of_nat_of_neg_add_one hp hm,
    ← hp.sum_add_tsum_nat_add n,← hm.sum_add_tsum_nat_add n]
  push_cast
  ring

private theorem tail (u : ℕ → ℂ) {A R h c : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hh : 0 < h) (hc : 0 < c)
    (hu : ∀ j, ‖u j‖ ≤ A*Real.exp (-c*(R+(j:ℝ)*h)^2)) :
    ‖∑' j, u j‖ ≤ A*Real.exp (-c*R^2)/(1-Real.exp (-2*c*R*h)) := by
  obtain ⟨hi,hb⟩ := qht_gaussian_lattice_tail hA hR hh hc u hu
  exact (norm_tsum_le_tsum_norm hi.norm).trans hb

theorem oscillator_gaussian_poisson_residue
    (f F : ℤ → ℂ) (hf : Summable f) (hF : Summable F)
    {h H A B c d s : ℝ} (hh : 0 < h) (hH : 0 < H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hd : 0 < d)
    (hs : |s| ≤ H/2) (n : ℕ) (hn : 0 < n)
    (hfG : ∀ j : ℤ, ‖f j‖ ≤ A*Real.exp (-c*(h*(j:ℝ))^2))
    (hFG : ∀ j : ℤ, ‖F j‖ ≤ B*Real.exp (-d*(s+H*(j:ℝ))^2))
    (hP : (h:ℂ)*(∑' j : ℤ, f j) = ∑' j : ℤ, F j) :
    ‖(h:ℂ)*((∑ j ∈ Finset.range n, f j)+(∑ j ∈ Finset.range n, f (-((j:ℤ)+1))))-F 0‖ ≤
      2*h*(A*Real.exp (-c*(h*n)^2)/(1-Real.exp (-2*c*(h*n)*h))) +
      2*(B*Real.exp (-d*(H/2)^2)/(1-Real.exp (-2*d*(H/2)*H))) := by
  let S := (∑ j ∈ Finset.range n, f j)+(∑ j ∈ Finset.range n, f (-((j:ℤ)+1)))
  let R : ℝ := h*n
  let T : ℝ := H/2
  let U := A*Real.exp (-c*R^2)/(1-Real.exp (-2*c*R*h))
  let V := B*Real.exp (-d*T^2)/(1-Real.exp (-2*d*T*H))
  let P := ∑' j : ℕ, f (j+n)
  let N := ∑' j : ℕ, f (-((j:ℤ)+n+1))
  let P' := ∑' j : ℕ, F (j+1)
  let N' := ∑' j : ℕ, F (-((j:ℤ)+1))
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have envelope {a c x X : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
      (hx : 0 ≤ x) (hX : x ≤ |X|) :
      a*Real.exp (-c*X^2) ≤ a*Real.exp (-c*x^2) := by
    have H := mul_self_le_mul_self hx hX
    rw [← pow_two,← pow_two,sq_abs] at H
    have he := mul_le_mul_of_nonneg_left H hc
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha
  have hP₁ : ‖P‖ ≤ U := by
    refine tail (fun j : ℕ => f (j+n)) hA hR hh hc fun j => (hfG _).trans ?_
    apply envelope hA hc.le (by positivity)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    unfold R
    ring_nf
    rfl
  have hN₁ : ‖N‖ ≤ U := by
    refine tail (fun j : ℕ => f (-((j:ℤ)+n+1))) hA hR hh hc fun j => (hfG _).trans ?_
    apply envelope hA hc.le (by positivity)
    push_cast
    have H : h * -((j:ℝ)+(n:ℝ)+1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh.le (neg_nonpos.mpr (by positivity))
    rw [abs_of_nonpos H]
    unfold R
    nlinarith
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hs
  have hP₂ : ‖P'‖ ≤ V := by
    refine tail (fun j : ℕ => F (j+1)) hB hT hH hd fun j => (hFG _).trans ?_
    apply envelope hB hd.le (by positivity)
    push_cast
    apply (le_abs_self _).trans' ?_
    unfold T
    nlinarith
  have hN₂ : ‖N'‖ ≤ V := by
    refine tail (fun j : ℕ => F (-((j:ℤ)+1))) hB hT hH hd fun j => (hFG _).trans ?_
    apply envelope hB hd.le (by positivity)
    push_cast
    apply (neg_le_abs _).trans' ?_
    unfold T
    nlinarith
  have hf' : (∑' j : ℤ, f j) = S+P+N := residue f hf n
  have hF' : (∑' j : ℤ, F j) = F 0+P'+N' := by
    have hp : Summable (fun j : ℕ => F j) := hF.comp_injective Nat.cast_injective
    have hm : Summable (fun j : ℕ => F (-((j:ℤ)+1))) := hF.comp_injective (fun a b H => by omega)
    rw [tsum_of_nat_of_neg_add_one hp hm,← hp.sum_add_tsum_nat_add 1]
    simp [P',N',add_assoc]
  have he : (h:ℂ)*S-F 0 = (P'+N') - (h:ℂ)*(P+N) := by
    rw [hf',hF'] at hP
    linear_combination hP
  change ‖(h:ℂ)*S-F 0‖ ≤ 2*h*U + 2*V
  rw [he]
  have hfirst : ‖P'+N'‖ ≤ 2*V :=
    (norm_add_le _ _).trans ((add_le_add hP₂ hN₂).trans_eq (by ring))
  have hlast : ‖(h:ℂ)*(P+N)‖ ≤ 2*h*U := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    have hbnd := (norm_add_le P N).trans (add_le_add hP₁ hN₁)
    exact (mul_le_mul_of_nonneg_left hbnd hh.le).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hlast).trans_eq (by ring))

private theorem centered_idx_bound (q : ℕ) (hq : 0 < q) (z : Qubits q) :
    |(idx z:ℝ)| ≤ ((2:ℝ)^q)/2 := by
  let n : ℕ := 2^(q-1)
  have he : 2^q = n+n := by
    change 2^q = 2^(q-1)+2^(q-1)
    nth_rw 1 [show q = (q-1)+1 by omega, pow_succ]
    omega
  have H := (bitsEquivFin q z).isLt
  rw [bitsEquivFin_apply,he] at H
  have hnr : (2:ℝ)^q = (n:ℝ)+n := by exact_mod_cast he
  change |(((bitsToNat z:ℤ)-(n:ℤ):ℤ):ℝ)| ≤ _
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rw [hnr]
  apply abs_le.mpr
  have hb₀ : 0 ≤ (bitsToNat z:ℝ) := by positivity
  have hb₁ : (bitsToNat z:ℝ) ≤ (n:ℝ)+n := by exact_mod_cast H.le
  constructor <;> linarith

private theorem sampled_fourier_residual (q : ℕ) (hq : 0 < q) (f : ℝ → ℂ) (hf : Continuous f)
    {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hG : ∀ x, ‖f x‖ ≤ A*Real.exp (-c*x^2))
    (hF : ∀ x, ‖𝓕 f x‖ ≤ A*Real.exp (-c*x^2)) (neg : Bool) :
    ‖act (if neg then star (section5_centered_fourier q) else section5_centered_fourier q)
        (sampled q f) -
      sampled q (fun x => 𝓕 f ((if neg then 1 else -1)*x))‖ ≤
      Real.sqrt ((2:ℝ)^q)*Real.sqrt (h q) *
        (4*A*Real.exp (-c*(2:ℝ)^q/4)/(1-Real.exp (-c))) := by
  let M : ℝ := (2:ℝ)^q
  let b := h q
  let H := Real.sqrt M
  let n : ℕ := 2^(q-1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; exact one_le_pow₀ (by norm_num)
  have hb : 0 < b := h_pos q
  have hH : 0 < H := Real.sqrt_pos.mpr hM
  have hHs : H^2 = M := Real.sq_sqrt hM.le
  have hbe : b = H⁻¹ := rfl
  have hb₁ : b ≤ 1 := by
    rw [hbe]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hM₁)
  have hbH : b*H = 1 := inv_mul_cancel₀ hH.ne'
  have hn : 0 < n := by dsimp [n]; positivity
  have hnM : (n:ℝ)+(n:ℝ) = M := by
    change (↑(2^(q-1):ℕ):ℝ)+(↑(2^(q-1):ℕ):ℝ) = _
    push_cast
    dsimp [M]
    have Hq : (2:ℝ)^q = (2:ℝ)^(q-1)*2 := by
      conv_lhs => rw [show q = (q-1)+1 by omega,pow_succ]
    rw [Hq]
    ring
  have hbn : b*(n:ℝ) = H/2 := by
    have H' := congrArg (b*·) hnM
    rw [← hHs,pow_two,← mul_assoc,hbH,one_mul] at H'
    linarith
  let E := 4*A*Real.exp (-c*M/4)/(1-Real.exp (-c))
  have hd : 0 < 1-Real.exp (-c) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
    linarith
  have hE : 0 ≤ E := by unfold E; positivity
  have hpoint (z : Qubits q) :
      ‖(act (if neg then star (section5_centered_fourier q) else section5_centered_fourier q)
        (sampled q f) - sampled q (fun x => 𝓕 f ((if neg then 1 else -1)*x))) z‖ ≤
         Real.sqrt b*E := by
    let s := (if neg then 1 else -1:ℝ)*(b*(idx z:ℝ))
    have hsign : |(if neg then 1 else -1:ℝ)| = 1 := by cases neg <;> norm_num
    have hs : |s| ≤ H/2 := by
      unfold s
      rw [abs_mul,hsign,one_mul,abs_mul,abs_of_pos hb,← hbn]
      exact mul_le_mul_of_nonneg_left (by linarith [centered_idx_bound q hq z,hnM]) hb.le
    let g (x : ℝ) := Complex.exp ((↑(-2*Real.pi*x*(b*s)):ℂ)*Complex.I)*f (b*x)
    let G (x : ℝ) := 𝓕 f (s+H*x)
    have hgg (x : ℝ) : ‖g x‖ ≤ A*Real.exp (-c*(b*x)^2) := by
      have hh : ‖Complex.exp ((↑(-2*Real.pi*x*(b*s)):ℂ)*Complex.I)‖ = 1 := by
        simp [Complex.norm_exp,Complex.mul_re]
      rw [show g x = _ from rfl,norm_mul,hh,one_mul]
      exact hG _
    have hgBig : g =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) :=
      gaussian_cocompact (s := 0) hA hc hb (fun x => by simpa only [zero_add] using hgg x)
    have hGs : Summable (fun j : ℤ => G j) := by
      exact gaussian_summable hA hc hH (fun x => hF _)
    have hgs : Summable (fun j : ℤ => g j) :=
      summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
        (hgBig.comp_tendsto Int.tendsto_coe_cofinite)
    have hconv (x : ℝ) : (x+b*s)/b = s+H*x := by
      apply (div_eq_iff hb.ne').2
      linear_combination -x*hbH + b*s
    have hP : (b:ℂ)*(∑' j : ℤ, g j) = ∑' j : ℤ, G j := by
      have hp := qht_modulated_scaled_poisson f hf hb (b*s) hgBig (by simpa only [hconv] using hGs)
      simpa only [g,G,hconv] using hp
    have hres := oscillator_gaussian_poisson_residue (fun j : ℤ => g j) (fun j : ℤ => G j)
      hgs hGs hb hH hA hA hc hc hs n hn (fun j => hgg j) (fun j => hF _) hP
    have hd' : 1-Real.exp (-c) ≤ 1-Real.exp (-c*M) := by
      have h := mul_le_mul_of_nonneg_left hM₁ hc.le
      linarith [Real.exp_le_exp.mpr (show -c*M ≤ -c by linarith)]
    have hex : -c*(H/2)^2 = -c*M/4 := by rw [div_pow,hHs]; ring
    have hbexp : -2*c*(H/2)*b = -c := by
      calc
        _ = -c*(b*H) := by ring
        _ = _ := by rw [hbH,mul_one]
    have hHexp : -2*c*(H/2)*H = -c*M := by
      rw [← hHs]
      ring
    rw [hbn,hex,hbexp,hHexp] at hres
    have hres' : ‖(b:ℂ)*((∑ j ∈ Finset.range n, g ((j:ℤ):ℝ))+
        (∑ j ∈ Finset.range n, g ((-((j:ℤ)+1)):ℝ)))-𝓕 f s‖ ≤ E := by
      have HB := div_le_div_of_nonneg_left (by positivity : 0 ≤ A*Real.exp (-c*M/4)) hd hd'
      have HB' := mul_le_mul_of_nonneg_right hb₁
        (show 0 ≤ A*Real.exp (-c*M/4)/(1-Real.exp (-c)) by positivity)
      have Hbound : 2*b*(A*Real.exp (-c*M/4)/(1-Real.exp (-c))) +
          2*(A*Real.exp (-c*M/4)/(1-Real.exp (-c*M))) ≤ E := calc
        _ ≤ 2*(1*(A*Real.exp (-c*M/4)/(1-Real.exp (-c)))) +
            2*(A*Real.exp (-c*M/4)/(1-Real.exp (-c))) := by linarith only [HB,HB']
        _ = _ := by unfold E; ring
      have hzero : G (0:ℤ) = 𝓕 f s := by simp [G]
      rw [hzero] at hres
      simpa only [Int.cast_neg,Int.cast_add,Int.cast_one] using hres.trans Hbound
    have he (y : Qubits q) :
        Complex.exp ((↑((if neg then -1 else 1)*2*Real.pi*(b*(idx y:ℝ))*(b*(idx z:ℝ))):ℂ)*Complex.I) *
            f (b*(idx y:ℝ)) = g (idx y) := by
      unfold g s
      congr 2
      cases neg <;> simp only [Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul] <;> push_cast <;> ring
    change ‖act (if neg then star (section5_centered_fourier q) else section5_centered_fourier q)
      (sampled q f) z - (Real.sqrt b:ℂ)*𝓕 f s‖ ≤ _
    rw [centered_action]
    change ‖(Real.sqrt b:ℂ)*(b:ℂ)*
      (∑ y : Qubits q, Complex.exp ((↑((if neg then -1 else 1)*2*Real.pi*(b*(idx y:ℝ))*(b*(idx z:ℝ))):ℂ)*Complex.I) *
            f (b*(idx y:ℝ))) -
      (Real.sqrt b:ℂ)*𝓕 f s‖ ≤ _
    simp_rw [he]
    rw [centered_integer_sum q hq (fun j : ℤ => g j)]
    rw [mul_assoc, ← mul_sub, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simpa only [n,Int.cast_neg,Int.cast_add,Int.cast_one] using hres'
  let X := act (if neg then star (section5_centered_fourier q) else section5_centered_fourier q) (sampled q f)
    - sampled q (fun x => 𝓕 f ((if neg then 1 else -1)*x))
  change ‖X‖ ≤ H*Real.sqrt b*E
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq,mul_pow,mul_pow,hHs]
  calc
    _ ≤ ∑ _ : Qubits q, (Real.sqrt b*E)^2 := Finset.sum_le_sum
      (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hpoint z) _)
    _ = _ := by simp [M,mul_pow,mul_assoc]

theorem oscillator_factorial_absorption (c : ℝ) (hc : 0 < c) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ k : ℕ, (k:ℝ) ≤ M^(4/9:ℝ) →
      Real.sqrt (k.factorial:ℝ)*Real.exp (-c*M) ≤ Real.exp (-c*M/2) := by
  let M₀ := max 1 ((3/c)^(9/2:ℝ))
  refine ⟨M₀,le_max_left _ _,?_⟩
  intro M hM k hk
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hMp : 0 < M := zero_lt_one.trans_le hM₁
  have hMc : 3/c ≤ M^(2/9:ℝ) := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (3/c)^(9/2:ℝ))
      ((le_max_right _ _).trans hM) (by norm_num : (0:ℝ) ≤ 2/9)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 3/c),show (9/2:ℝ)*(2/9)=1 by norm_num,
      Real.rpow_one] at H
  have hb : 3*M^(7/9:ℝ) ≤ c*M := by
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hMc) (Real.rpow_nonneg hMp.le (7/9))
    calc
      _ ≤ M^(2/9:ℝ)*c*M^(7/9:ℝ) := by simpa [mul_assoc,mul_comm,mul_left_comm] using H
      _ = _ := by
        rw [mul_comm (M^(2/9:ℝ)) c,mul_assoc,← Real.rpow_add hMp,
          show (2/9:ℝ)+(7/9:ℝ)=1 by norm_num,Real.rpow_one]
  have hfac : (k.factorial:ℝ) ≤ Real.exp (c*M) := by
    by_cases h : k = 0
    · simp [h,Real.one_le_exp_iff,mul_nonneg hc.le hMp.le]
    · have hkp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hkM' : (k:ℝ) ≤ M := hk.trans (by
        nth_rw 2 [← Real.rpow_one M]
        exact Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num))
      have hlog : Real.log (k:ℝ) ≤ 3*M^(1/3:ℝ) := by
        calc
          _ ≤ Real.log M := Real.log_le_log hkp hkM'
          _ ≤ M^(1/3:ℝ)/(1/3:ℝ) := Real.log_le_rpow_div hMp.le (by norm_num)
          _ = _ := by ring
      have hkl : (k:ℝ)*Real.log (k:ℝ) ≤ c*M := by
        calc
          _ ≤ M^(4/9:ℝ)*(3*M^(1/3:ℝ)) := by gcongr
          _ = 3*M^(7/9:ℝ) := by
            calc
              _ = 3*(M^(4/9:ℝ)*M^(1/3:ℝ)) := by ring
              _ = _ := by
                rw [← Real.rpow_add hMp,show (4/9:ℝ)+1/3=7/9 by norm_num]
          _ ≤ _ := hb
      calc
        _ ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
        _ = Real.exp ((k:ℝ)*Real.log (k:ℝ)) := by rw [Real.exp_nat_mul,Real.exp_log hkp]
        _ ≤ _ := Real.exp_le_exp.mpr hkl
  have he : Real.sqrt (k.factorial:ℝ) ≤ Real.exp (c*M/2) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [pow_two,← Real.exp_add,show c*M/2+c*M/2 = c*M by ring]
    exact hfac
  calc
    _ ≤ Real.exp (c*M/2)*Real.exp (-c*M) := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


private theorem oscillator_norm_hybrid {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M ∈ Matrix.unitaryGroup I ℂ)
    (u v w : EuclideanSpace ℂ I) {e₁ e₂ : ℝ}
    (huv : ‖u-v‖ ≤ e₁) (hvw : ‖act M v-w‖ ≤ e₂) :
    ‖act M u-w‖ ≤ e₁+e₂ := by
  calc
    ‖act M u-w‖ = ‖(act M u-act M v)+(act M v-w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖act M u-act M v‖+‖act M v-w‖ := norm_add_le _ _
    _ ≤ e₁+e₂ := by rw [← act_sub, act_norm_of_mem_unitaryGroup hM]; exact add_le_add huv hvw

private noncomputable def stages (t : ℝ) : Fin 8 → GaussianShape :=
  let r := Real.tan (t/2)
  let s₀ := startShape
  let s₁ := s₀.F (-1)
  let s₂ := s₁.shift r
  let s₃ := s₂.F 1
  let s₄ := s₃.shift (Real.sin t)
  let s₅ := s₄.F (-1)
  let s₆ := s₅.shift r
  let s₇ := s₆.F 1
  ![s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇]

private theorem stages_continuous (j : Fin 8) : ShapeContinuous (fun t => stages t j) := by
  have H0 : ShapeContinuous (fun _ => startShape) :=
    ⟨continuousOn_const,continuousOn_const,continuousOn_const,continuousOn_const⟩
  have H1 := H0.fourier (-1)
  have H2 := H1.shift half_tan
  have H3 := H2.fourier 1
  have H4 := H3.shift Real.continuous_sin.continuousOn
  have H5 := H4.fourier (-1)
  have H6 := H5.shift half_tan
  have H7 := H6.fourier 1
  fin_cases j <;> first | exact H0 | exact H1 | exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H7

private theorem common_stage_envelope :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ (t : ℝ), |t| ≤ Real.pi/2 → ∀ (k : ℕ) (j : Fin 8) (x : ℝ),
        ‖(stages t j).wave k x‖ ≤ B*Real.sqrt (k.factorial:ℝ)*Real.exp (-c*x^2) := by
  classical
  have hex (j : Fin 8) := GaussianShape.uniform_envelope (stages_continuous j)
  choose A a hA ha hg using hex
  let B := ∑ j : Fin 8, A j
  let c := (∑ j : Fin 8, (a j)⁻¹)⁻¹
  have hB (j : Fin 8) : A j ≤ B := Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_univ _)
  have hdiv (j : Fin 8) : (a j)⁻¹ ≤ ∑ j : Fin 8, (a j)⁻¹ :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (ha j).le) (Finset.mem_univ _)
  have hc : 0 < c := by unfold c; exact inv_pos.mpr ((inv_pos.mpr (ha 0)).trans_le (hdiv 0))
  refine ⟨B,c,(hA 0).trans_le (hB 0),hc,?_⟩
  intro t ht k j x
  have hca : c ≤ a j := by
    unfold c
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (ha j)) (hdiv j)
  have ht' : t ∈ halfTime := abs_le.mp ht
  apply (hg j t ht' k x).trans
  have HB : 0 ≤ B := le_trans (hA 0).le (hB 0)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right (hB j) (Real.sqrt_nonneg _)
  · exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hca (sq_nonneg x)])
  · positivity
  · positivity

private theorem fourier_residual_exponential {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ (q k : ℕ), (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
      Real.sqrt ((2:ℝ)^q)*Real.sqrt (h q) *
        (4*(K*Real.sqrt (k.factorial:ℝ))*Real.exp (-a*(2:ℝ)^q/4)/(1-Real.exp (-a))) ≤
        B*Real.exp (-c*(2:ℝ)^q) := by
  obtain ⟨M₀,hM₀,hfac⟩ := oscillator_factorial_absorption (a/4) (by positivity)
  let R := Real.sqrt ((⌈M₀⌉₊).factorial:ℝ)
  let W := max 1 R
  let B := (4*K/(1-Real.exp (-a)))*W*(16/a)
  have hd : 0 < 1-Real.exp (-a) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
    linarith
  have hW : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,a/16,by dsimp [B]; positivity,by positivity,?_⟩
  intro q k hk
  let M := (2:ℝ)^q
  have hM : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; exact one_le_pow₀ (by norm_num)
  have hF : Real.sqrt (k.factorial:ℝ)*Real.exp (-a*M/4) ≤ W*Real.exp (-a*M/8) := by
    by_cases h : M₀ ≤ M
    · have H := hfac M h k hk
      have hb : (1:ℝ) ≤ W := le_max_left _ _
      calc
        _ ≤ Real.exp (-a*M/8) := by
          rw [show -(a/4)*M = -a*M/4 by ring,
            show -a*M/4/2 = -a*M/8 by ring] at H
          exact H
        _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _) hb
    · have hk' : (k:ℝ) ≤ M :=
        hk.trans ((Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num : (4/9:ℝ) ≤ 1)).trans_eq
          (Real.rpow_one M))
      have hk₀ : k ≤ ⌈M₀⌉₊ := by
        exact_mod_cast hk'.trans ((le_of_not_ge h).trans (Nat.le_ceil M₀))
      have hR : Real.sqrt (k.factorial:ℝ) ≤ W :=
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le hk₀)).trans (le_max_right _ _)
      calc
        _ ≤ W*Real.exp (-a*M/4) := mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hW.le
  have hSQ : Real.sqrt M ≤ M := by
    exact (Real.sqrt_le_iff).mpr ⟨hM.le,by nlinarith [mul_le_mul_of_nonneg_right hM₁ hM.le]⟩
  have hh : Real.sqrt (h q) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    change (Real.sqrt M)⁻¹ ≤ 1^2
    rw [one_pow]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hM₁)
  have hMexp : M ≤ (16/a)*Real.exp (a*M/16) := by
    have h := Real.add_one_le_exp (a*M/16)
    have h' := mul_le_mul_of_nonneg_left (show a*M/16 ≤ Real.exp (a*M/16) by linarith) (show 0 ≤ 16/a by positivity)
    calc
      M = (16/a)*(a*M/16) := by field_simp [ha.ne']
      _ ≤ _ := h'
  change Real.sqrt M * Real.sqrt (h q) *
      (4*(K*Real.sqrt (k.factorial:ℝ))*Real.exp (-a*M/4)/(1-Real.exp (-a))) ≤ B*Real.exp (-(a/16)*M)
  calc
    _ ≤ M*1*(4*K/(1-Real.exp (-a))*(W*Real.exp (-a*M/8))) := by
      have E :
          4*(K*Real.sqrt (k.factorial:ℝ))*Real.exp (-a*M/4)/(1-Real.exp (-a)) =
          4*K/(1-Real.exp (-a))*(Real.sqrt (k.factorial:ℝ)*Real.exp (-a*M/4)) := by ring
      rw [E]
      gcongr
    _ ≤ ((16/a)*Real.exp (a*M/16))*1*(4*K/(1-Real.exp (-a))*(W*Real.exp (-a*M/8))) := by gcongr
    _ = _ := by
      dsimp [B]
      rw [show -(a/16)*M = a*M/16+(-a*M/8) by ring,Real.exp_add]
      ring

theorem solution :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q k : ℕ, 0 < q → (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
      ∀ t : ℝ, |t| ≤ Real.pi/2 →
        ‖act (section5_oscillator_chirps q (-(Real.tan (t/2))/4) (-(Real.sin t)/4))
            (discreteHermiteKet q k) -
          section5_phase (-((k:ℝ)+1/2)*t) • discreteHermiteKet q k‖ ≤
          B*Real.exp (-c*(2:ℝ)^q) := by
  obtain ⟨K,a,hK,ha,hbounds⟩ := common_stage_envelope
  obtain ⟨B,c,hB,hc,hres⟩ := fourier_residual_exponential hK ha
  refine ⟨4*B,c,by positivity,hc,?_⟩
  intro q k hq hk t ht
  let r := Real.tan (t/2)
  let u := Real.sin t
  let F := section5_centered_fourier q
  let D := fun v : ℝ => section5_position_chirp q (-v/4)
  let g := stages t
  let v (i : Fin 8) := sampled q ((g i).wave k)
  let E := B*Real.exp (-c*(2:ℝ)^q)
  have he : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨C,_,hCu⟩ := section5_elementary_centered_qft q hq
  have hFu : F ∈ Matrix.unitaryGroup (Qubits q) ℂ := by
    change section5_centered_fourier q ∈ _
    rw [← hCu]
    exact circuit_unitary_mem_unitaryGroup C
  have hFiu : star F ∈ Matrix.unitaryGroup (Qubits q) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hFu
  have hDu (x : ℝ) : D x ∈ Matrix.unitaryGroup (Qubits q) ℂ := by
    exact section5_diagonal_phase_unitary (fun z => (-x/4)*scalarGrid z^2)
  have HF (i j : Fin 8) (ε : Bool)
      (hj : g j = (g i).F (if ε then 1 else -1)) :
      ‖act (if ε then star F else F) (v i)-v j‖ ≤ E := by
    have H (x : ℝ) : 𝓕 ((g i).wave k) ((if ε then 1 else -1)*x) = (g j).wave k x := by
      rw [hj]
      cases ε
      · simpa only [Bool.false_eq_true,if_false,neg_one_mul] using (g i).wave_Finv k x
      · simpa only [if_true,one_mul] using (g i).wave_F k x
    have hG' (y : ℝ) : ‖𝓕 ((g i).wave k) y‖ ≤ K*Real.sqrt (k.factorial:ℝ)*Real.exp (-a*y^2) := by
      cases ε
      · have HH := H (-y)
        simp only [Bool.false_eq_true,if_false,neg_one_mul,neg_neg] at HH
        rw [HH]
        simpa only [neg_sq] using hbounds t ht k j (-y)
      · have HH := H y
        simp only [if_true,one_mul] at HH
        rw [HH]
        exact hbounds t ht k j y
    have hstep := sampled_fourier_residual q hq ((g i).wave k) ((g i).wave_continuous k)
      (show 0 ≤ K*Real.sqrt (k.factorial:ℝ) by positivity) ha (hbounds t ht k i) hG' ε
    simpa only [v,F,H] using hstep.trans (hres q k hk)
  have HD (i j : Fin 8) (x : ℝ) (hj : g j = (g i).shift x) : act (D x) (v i) = v j := by
    have HH : (fun y : ℝ => Complex.exp (-(Real.pi:ℂ)*Complex.I*(x:ℂ)*y^2)*(g i).wave k y) =
        (g j).wave k := by
      rw [hj]
      exact funext ((g i).wave_chirp k x)
    exact (chirp_samples q x ((g i).wave k)).trans (congrArg (sampled q) HH)
  let w₁ := act F (v 0)
  let w₂ := act (D r) w₁
  let w₃ := act (star F) w₂
  let w₄ := act (D u) w₃
  let w₅ := act F w₄
  let w₆ := act (D r) w₅
  let w₇ := act (star F) w₆
  have h₁ : ‖w₁-v 1‖ ≤ E := HF 0 1 false rfl
  have h₂ : ‖w₂-v 2‖ ≤ E := by
    change ‖act (D r) w₁-v 2‖ ≤ _
    rw [← HD 1 2 r rfl,← act_sub,act_norm_of_mem_unitaryGroup (hDu r)]
    exact h₁
  have h₃ : ‖w₃-v 3‖ ≤ 2*E := by
    have H := oscillator_norm_hybrid (star F) hFiu w₂ (v 2) (v 3) h₂ (HF 2 3 true rfl)
    simpa only [w₃,two_mul] using H
  have h₄ : ‖w₄-v 4‖ ≤ 2*E := by
    change ‖act (D u) w₃-v 4‖ ≤ _
    rw [← HD 3 4 u rfl,← act_sub,act_norm_of_mem_unitaryGroup (hDu u)]
    exact h₃
  have h₅ : ‖w₅-v 5‖ ≤ 3*E := by
    have H := oscillator_norm_hybrid F hFu w₄ (v 4) (v 5) h₄ (HF 4 5 false rfl)
    linarith
  have h₆ : ‖w₆-v 6‖ ≤ 3*E := by
    change ‖act (D r) w₅-v 6‖ ≤ _
    rw [← HD 5 6 r rfl,← act_sub,act_norm_of_mem_unitaryGroup (hDu r)]
    exact h₅
  have h₇ : ‖w₇-v 7‖ ≤ 4*E := by
    have H := oscillator_norm_hybrid (star F) hFiu w₆ (v 6) (v 7) h₆ (HF 6 7 true rfl)
    linarith
  have h0 : v 0 = discreteHermiteKet q k := start_samples q k
  have hv7 : v 7 = section5_phase (-((k:ℝ)+1/2)*t) • discreteHermiteKet q k := by
    rw [← h0]
    ext z
    change (Real.sqrt (h q):ℂ)*((endShape t).wave k (h q*(idx z:ℝ))) =
      section5_phase (-((k:ℝ)+1/2)*t)*((Real.sqrt (h q):ℂ)*startShape.wave k (h q*(idx z:ℝ)))
    rw [GaussianShape.wave_end t ht]
    have Hphase : Complex.exp (-((k:ℝ)+1/2:ℝ)*t*I) =
        section5_phase (-((k:ℝ)+1/2)*t) := by
      unfold section5_phase
      congr 1
      push_cast
      ring
    rw [Hphase]
    ring
  simpa only [w₇,w₆,w₅,w₄,w₃,w₂,w₁, F,D,r,u,hv7,h0, ← act_mul,
    section5_oscillator_chirps,section5_momentum_chirp,Matrix.mul_assoc, E,mul_assoc] using h₇
