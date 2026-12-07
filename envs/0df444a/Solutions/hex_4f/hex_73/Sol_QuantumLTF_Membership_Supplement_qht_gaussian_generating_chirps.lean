-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_gaussian_generating_chirps
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:21:21.663384+00:00
-- url     : https://prove2.me/submissions/7d65a053-b8a0-450a-a294-89671d203825

import Mathlib
open MeasureTheory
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

theorem solution (t : ℝ) (ht : |t| ≤ Real.pi/2) (s : ℂ) :
    let r := Real.tan (t/2)
    let G := fun (z : ℂ) (x : ℝ) =>
      Complex.exp (-(Real.pi:ℂ)*x^2+2*(Real.sqrt Real.pi:ℂ)*x*z-z^2/2)
    let L := fun (b : ℝ) (f : ℝ → ℂ) (x : ℝ) =>
      Complex.exp (-(Real.pi:ℂ)*Complex.I*(b:ℂ)*x^2)*f x
    let P := fun (b : ℝ) (f : ℝ → ℂ) => 𝓕 (L b (fun x => 𝓕 f (-x)))
    P r (L (Real.sin t) (P r (G s))) =
      fun x => Complex.exp (-(t:ℂ)*Complex.I/2)*G (Complex.exp (-(t:ℂ)*Complex.I)*s) x := by
  intro r G L P
  have H (z : ℂ) : G z = generator z := by
    funext x
    unfold G generator gauss
    congr 1
    have Hs : (Real.sqrt Real.pi:ℂ)^2 = (Real.pi:ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hn : (Real.sqrt Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [← Hs]
    field_simp [hn]
    ring
  rw [H,H]
  exact oscillator_three_chirps_on_generating_function t ht s
