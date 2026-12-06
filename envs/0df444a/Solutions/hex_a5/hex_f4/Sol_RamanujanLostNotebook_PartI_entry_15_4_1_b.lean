-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_4_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:58.898371+00:00
-- url     : https://prove2.me/submissions/bcf64d5f-6b9b-455c-a0a7-1db5d827c6a4

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_fe.hex_68.Def_RNotes_PartI_Chapter03_RRQuinticLambertBridge
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_4_1_b`

Title: Order-five elliptic representation b.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.4.1, p. 333, eq. (15.4.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)

noncomputable section

/-! The following product and differential identities are local reproductions
of the checked source bodies in RNotes.PartI.Chapter15.Entry_15_6_1,
so they do not require access to that module's private declarations. -/

private abbrev fm := RNotes.PartI.Chapter03.fm
private abbrev FC := RNotes.PartI.Chapter03.F
private abbrev LC := RNotes.PartI.Chapter03.lambert
private abbrev UR := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR

private theorem abs_disk (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    |t| < 1 := by rwa [abs_of_nonneg h0]

private theorem complex_disk (t : ℝ) (h : |t| < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

private theorem fifth_domain (t : ℝ) (h : domain t) : domain (t^5) :=
  ⟨pow_pos h.1 _,pow_lt_one₀ h.1.le h.2 (by decide)⟩

private theorem f_eq_real (t : ℝ) (h : |t| < 1) :
    f t = qPochR t t := by
  have hc := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t h
  unfold f
  rw [← hc,Complex.ofReal_re]

private theorem f_cast (t : ℝ) (h : |t| < 1) :
    (f t : ℂ) = fm (t : ℂ) := by
  rw [f_eq_real t h]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t h

private theorem f_pos (t : ℝ) (h : |t| < 1) : 0 < f t := by
  rw [f_eq_real t h]
  exact qPochR_pos t t h h

private theorem f_pos_dom (t : ℝ) (h : domain t) : 0 < f t :=
  f_pos t (abs_disk t h.1.le h.2)

private theorem f5_cast (t : ℝ) (h : domain t) :
    (f (t^5) : ℂ) = fm ((t:ℂ)^5) := by
  have h5 := fifth_domain t h
  simpa only [Complex.ofReal_pow] using
    f_cast (t^5) (abs_disk _ h5.1.le h5.2)

private theorem f_cont (t : ℝ) (h : |t| < 1) : ContinuousAt f t := by
  have hd := RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm
    (complex_disk t h)
  exact hd.real_of_complex.continuousAt

private theorem FC_cast (t : ℝ) (h : domain t) :
    FC (t:ℂ) = (UR t:ℂ) := by
  have ha := abs_disk t h.1.le h.2
  exact (RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC _ (complex_disk t ha)).trans
    (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t ha).symm

private theorem u_eq_unit (t : ℝ) (h : domain t) :
    u t = Real.rpow t (1/5)*UR t := by
  have hc := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t
    (abs_disk t h.1.le h.2)
  unfold RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC at hc
  change (UR t:ℂ) =
    qPochhammerInfinity (t:ℂ) ((t:ℂ)^5) *
      qPochhammerInfinity ((t:ℂ)^4) ((t:ℂ)^5) /
    (qPochhammerInfinity ((t:ℂ)^2) ((t:ℂ)^5) *
      qPochhammerInfinity ((t:ℂ)^3) ((t:ℂ)^5)) at hc
  simp only [u,Complex.ofReal_pow]
  rw [← hc,Complex.ofReal_re]

private theorem u_eq_old (t : ℝ) (h : domain t) :
    u t = RNotes.PartI.Chapter02.R t := by
  rw [u_eq_unit t h]
  change t^((1:ℝ)/5)*RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR t =
    RNotes.PartI.Chapter02.R t
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit t h.1 h.2).symm

private theorem u_pos (t : ℝ) (h : domain t) : 0 < u t := by
  rw [u_eq_unit t h]
  exact mul_pos (Real.rpow_pos_of_pos h.1 _)
    (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_pos t
      (abs_disk t h.1.le h.2))

private theorem u5_cast (t : ℝ) (h : domain t) :
    ((u t^5 : ℝ) : ℂ) = (t:ℂ)*(FC (t:ℂ))^5 := by
  have hroot : (Real.rpow t (1/5))^5 = t := by
    change (t^((1:ℝ)/5))^5 = t
    exact RNotes.PartI.Chapter02.T1RRAnalytic.fifth_root t h.1
  rw [u_eq_unit t h,mul_pow,hroot]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,FC_cast t h]

/-! ## Differential equation of the auxiliary positive coordinate. -/

private def L (t : ℝ) : ℝ := (LC (t:ℂ)).re

private def S (t : ℝ) : ℝ := (u t)^5 + ((u t)^5)⁻¹

private theorem S_pos (t : ℝ) (h : domain t) : 0 < S t := by
  unfold S
  exact add_pos (pow_pos (u_pos t h) _) (inv_pos.mpr (pow_pos (u_pos t h) _))

private def w (t : ℝ) : ℝ := t * f (t^5)^6 / f t^6

private def v (t : ℝ) : ℝ := Real.sqrt t * f (t^5)^3 / f t^3

private theorem w_pos (t : ℝ) (h : domain t) : 0 < w t := by
  unfold w
  exact div_pos (mul_pos h.1 (pow_pos (f_pos_dom _ (fifth_domain t h)) _))
    (pow_pos (f_pos_dom t h) _)

private theorem v_pos (t : ℝ) (h : domain t) : 0 < v t := by
  unfold v
  exact div_pos (mul_pos (Real.sqrt_pos.2 h.1)
      (pow_pos (f_pos_dom _ (fifth_domain t h)) _))
    (pow_pos (f_pos_dom t h) _)

private theorem v_sq (t : ℝ) (h : domain t) : v t^2 = w t := by
  unfold v w
  rw [div_pow,mul_pow,Real.sq_sqrt h.1.le]
  field_simp [(f_pos_dom t h).ne'] <;> ring

/-- Use the real part of the complex Lambert sum, so no second
termwise-differentiation or Lambert convergence proof is needed. -/
private theorem f_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt f (-f t*L t/t) t := by
  have ha := abs_disk t h.1.le h.2
  have hn := complex_disk t ha
  have hd0 := RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn
  have hd : HasDerivAt fm (deriv fm (t:ℂ)) (t:ℂ) :=
    hd0.differentiableAt.hasDerivAt
  have hl : (t:ℂ)*deriv fm (t:ℂ) = -fm (t:ℂ)*LC (t:ℂ) :=
    RNotes.PartI.Chapter02.ProductDerivative.mul_deriv_fm hn
  rw [← f_cast t ha] at hl
  have he' : t*(deriv fm (t:ℂ)).re = -f t*L t := by
    simpa [L,Complex.mul_re,Complex.neg_re,Complex.neg_im] using
      congrArg Complex.re hl
  have hc : (deriv fm (t:ℂ)).re = -f t*L t/t := by
    apply (eq_div_iff h.1.ne').2
    simpa only [mul_comm] using he'
  have hr := hd.real_of_complex
  change HasDerivAt f (deriv fm (t:ℂ)).re t at hr
  rw [hc] at hr
  exact hr

private theorem f5_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt (fun y : ℝ => f (y^5))
      (-5*f (t^5)*L (t^5)/t) t := by
  have hp : HasDerivAt (fun y : ℝ => y^5) (5*t^4) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub] using (hasDerivAt_pow 5 t)
  have hh := (f_hasDerivAt (t^5) (fifth_domain t h)).comp
    (h := fun y : ℝ => y^5) t hp
  have he : (-f (t^5)*L (t^5)/t^5)*(5*t^4) =
      -5*f (t^5)*L (t^5)/t := by
    field_simp [h.1.ne'] <;> ring
  change HasDerivAt (fun y : ℝ => f (y^5))
    ((-f (t^5)*L (t^5)/t^5)*(5*t^4)) t at hh
  rwa [he] at hh

private theorem scalar_real (t : ℝ) (h : domain t) :
    1+6*(L t-5*L (t^5)) = t*S t*f (t^5)^5/f t := by
  have hn := complex_disk t (abs_disk t h.1.le h.2)
  have hn0 : (t:ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hc := RNotes.PartI.Chapter03.RRQuinticLambertBridge.scalar_identity
    (t:ℂ) hn hn0
  have hu : ((u t:ℂ)^5) = (t:ℂ)*(FC (t:ℂ))^5 := by
    simpa only [Complex.ofReal_pow] using u5_cast t h
  have hcast : ((t*S t*f (t^5)^5/f t : ℝ):ℂ) =
      (t:ℂ)*(1/((t:ℂ)*(FC (t:ℂ))^5)+(t:ℂ)*(FC (t:ℂ))^5)*
        fm ((t:ℂ)^5)^5/fm (t:ℂ) := by
    unfold S
    push_cast
    rw [hu, f5_cast t h, f_cast t (abs_disk t h.1.le h.2)]
    simp only [one_div]
    ring
  have hc' : ((t*S t*f (t^5)^5/f t : ℝ):ℂ) =
      1+6*(LC (t:ℂ)-5*LC ((t:ℂ)^5)) := hcast.trans hc
  have hr := congrArg Complex.re hc'
  have hL5 : (LC ((t:ℂ)^5)).re = L (t^5) := by
    simp only [L,Complex.ofReal_pow]
  simpa [Complex.add_re,Complex.sub_re,Complex.mul_re,L,hL5,
    ← Complex.ofReal_pow] using hr.symm

private theorem w_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt w (w t*S t*f (t^5)^5/f t) t := by
  let a := f t
  let b := f (t^5)
  let da := -a*L t/t
  let db := -5*b*L (t^5)/t
  have ha : HasDerivAt f da t := f_hasDerivAt t h
  have hb : HasDerivAt (fun y : ℝ => f (y^5)) db t := f5_hasDerivAt t h
  have ha0 : a ≠ 0 := (f_pos_dom t h).ne'
  have hb0 : b ≠ 0 := (f_pos_dom _ (fifth_domain t h)).ne'
  have hd := ((hasDerivAt_id t).mul (hb.pow 6)).div (ha.pow 6)
    (pow_ne_zero 6 ha0)
  have hc : HasDerivAt w
      (((b^6+t*(6*b^5*db))*a^6-t*b^6*(6*a^5*da))/(a^6)^2) t := by
    convert hd using 1 <;> (try rfl) <;> simp [w,a,b] <;> ring
  have he :
      ((b^6+t*(6*b^5*db))*a^6-t*b^6*(6*a^5*da))/(a^6)^2 =
        w t*S t*f (t^5)^5/f t := by
    calc
      _ = (w t/t)*(1+6*(L t-5*L (t^5))) := by
        unfold w
        dsimp only [a,b,da,db]
        field_simp [(f_pos_dom t h).ne',h.1.ne'] <;> ring
      _ = _ := by
        rw [scalar_real t h]
        field_simp [(f_pos_dom t h).ne',h.1.ne'] <;> ring
  rwa [he] at hc

/-! ## Algebraic primitive from the fifth-power identity. -/

private theorem w_inv (t : ℝ) (h : domain t) :
    (w t)⁻¹ = f t^6/(t*f (t^5)^6) := by
  unfold w
  field_simp [h.1.ne',(f_pos_dom t h).ne',
    (f_pos_dom _ (fifth_domain t h)).ne'] <;> ring

private theorem quintic_diff (t : ℝ) (h : domain t) :
    ((u t)^5)⁻¹-(u t)^5=11+(w t)⁻¹ := by
  have hh := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real t h.1 h.2
  rw [← u_eq_old t h] at hh
  have h5 := fifth_domain t h
  have hf : RNotes.PartI.Chapter02.T1RRAnalytic.E t=f t :=
    (f_eq_real t (abs_disk t h.1.le h.2)).symm
  have hf5 : RNotes.PartI.Chapter02.T1RRAnalytic.E (t^5)=f (t^5) :=
    (f_eq_real _ (abs_disk _ h5.1.le h5.2)).symm
  rw [hf,hf5,← w_inv t h,one_div] at hh
  linarith only [hh]

private theorem S_sq (t : ℝ) (h : domain t) :
    S t^2=(11+(w t)⁻¹)^2+4 := by
  have hx := pow_ne_zero 5 (u_pos t h).ne'
  have hm : (u t)^5 * ((u t)^5)⁻¹ = 1 := mul_inv_cancel₀ hx
  calc
    _ = (((u t)^5)⁻¹-(u t)^5)^2+4 := by
      unfold S
      linear_combination 4*hm
    _ = _ := by rw [quintic_diff t h]


/-! The positive coordinate v = sqrt(w), and its derivative. -/

private theorem v_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt v t := by
  have ha := f_cont t (abs_disk t h0 h1)
  have h5 : |t^5| < 1 :=
    abs_disk _ (pow_nonneg h0 _) (pow_lt_one₀ h0 h1 (by decide))
  have hp : ContinuousAt (fun x : ℝ => x^5) t := continuousAt_id.pow 5
  have hb : ContinuousAt (fun x : ℝ => f (x^5)) t :=
    (f_cont (t^5) h5).comp_of_eq hp rfl
  exact (Real.continuous_sqrt.continuousAt.mul (hb.pow 3)).div
    (ha.pow 3) (pow_ne_zero 3 (f_pos t (abs_disk t h0 h1)).ne')

private theorem v_deriv (t : ℝ) (h : domain t) :
    HasDerivAt v (v t*S t*f (t^5)^5/(2*f t)) t := by
  have he : v =ᶠ[𝓝 t] (fun x : ℝ => Real.sqrt (w x)) := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝 t, domain x from isOpen_Ioo.mem_nhds h]
      with x hx
    rw [← v_sq x hx, Real.sqrt_sq (v_pos x hx).le]
  have hd := ((Real.hasDerivAt_sqrt (w_pos t h).ne').comp t
    (w_hasDerivAt t h)).congr_of_eventuallyEq he
  change HasDerivAt v (1/(2*Real.sqrt (w t))*
    (w t*S t*f (t^5)^5/f t)) t at hd
  refine hd.congr_deriv ?_
  rw [← v_sq t h, Real.sqrt_sq (v_pos t h).le]
  field_simp [(v_pos t h).ne', (f_pos_dom t h).ne'] <;> ring

/-! ## Constants and the elliptic kernel. -/

private def scale : ℝ := Real.rpow 5 (3 / 4 : ℝ)

private def modulus : ℝ :=
  1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)

private theorem scale_pos : 0 < scale := by
  unfold scale
  exact Real.rpow_pos_of_pos (by norm_num) _

private theorem scale_sq_rpow : scale^2 = Real.rpow 5 (3/2 : ℝ) := by
  calc
    scale^2 = (5 : ℝ) ^ ((3/4 : ℝ) * ((2 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5) (3/4 : ℝ) 2).symm
    _ = Real.rpow 5 (3/2 : ℝ) :=
      congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num)

private theorem scale_sq : scale^2 = 5 * Real.sqrt 5 := by
  calc
    scale^2 = (5 : ℝ) ^ (3/2 : ℝ) := scale_sq_rpow
    _ = (5 : ℝ) ^ (1+1/2 : ℝ) :=
      congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num)
    _ = (5 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ (1/2 : ℝ) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 5) 1 (1/2)
    _ = _ := congrArg₂ (fun a b : ℝ => a*b)
      (Real.rpow_one 5) (Real.sqrt_eq_rpow 5).symm

private theorem scale_four : scale^4 = 125 := by
  calc
    scale^4 = (scale^2)^2 := by ring
    _ = 125 := by
      rw [scale_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      norm_num

private theorem eps_inv_fifth :
    1 / ch15Epsilon^5 = (5*Real.sqrt 5-11)/2 := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have he : ch15Epsilon^5 = (11+5*Real.sqrt 5)/2 := by
    unfold ch15Epsilon
    linear_combination
      ((Real.sqrt (5:ℝ))^3+5*(Real.sqrt (5:ℝ))^2+
        15*Real.sqrt 5+35)/32 * hs
  have hm : ((5*Real.sqrt 5-11)/2)*((11+5*Real.sqrt 5)/2) = 1 := by
    linear_combination (25/4:ℝ)*hs
  rw [he]
  exact (div_eq_iff (by positivity : (11+5*Real.sqrt (5:ℝ))/2 ≠ 0)).2 hm.symm

private theorem modulus_formula : modulus = (scale^2-11)/(2*scale^2) := by
  have hn : Real.rpow 5 (-3/2 : ℝ) = (scale^2)⁻¹ := by
    calc
      Real.rpow 5 (-3/2 : ℝ) = (5 : ℝ) ^ (-(3/2 : ℝ)) :=
        congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num)
      _ = ((5 : ℝ) ^ (3/2 : ℝ))⁻¹ :=
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5) (3/2)
      _ = _ := congrArg (fun a : ℝ => a⁻¹) scale_sq_rpow.symm
  unfold modulus
  rw [eps_inv_fifth, hn, ← scale_sq]
  field_simp [scale_pos.ne'] <;> ring

private theorem modulus_pos : 0 < modulus := by
  have he : 0 < ch15Epsilon := by
    unfold ch15Epsilon
    positivity
  unfold modulus
  exact mul_pos (one_div_pos.mpr (pow_pos he 5))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (-3/2))

private theorem modulus_lt_one : modulus < 1 := by
  rw [modulus_formula]
  have hd : 0 < 2*scale^2 :=
    mul_pos (by norm_num) (pow_pos scale_pos 2)
  apply (div_lt_iff₀ hd).2
  nlinarith only [sq_nonneg scale]

private def angle (t : ℝ) : ℝ := 2 * Real.arctan (scale*v t)

private def ellKernel (x : ℝ) : ℝ :=
  1 / Real.sqrt (1-modulus*Real.sin x^2)

private def primitive (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..angle t, ellKernel x

private theorem ell_rad_pos (x : ℝ) : 0 < 1-modulus*Real.sin x^2 := by
  have hs : Real.sin x^2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hm := mul_le_mul_of_nonneg_left hs modulus_pos.le
  linarith only [hm, modulus_lt_one]

private theorem ell_cont : Continuous ellKernel := by
  unfold ellKernel
  apply Continuous.div continuous_const
  · fun_prop
  · intro x
    exact (Real.sqrt_pos.2 (ell_rad_pos x)).ne'

private theorem angle_deriv (t : ℝ) (h : domain t) :
    HasDerivAt angle
      (scale*v t*S t*f (t^5)^5/(f t*(1+(scale*v t)^2))) t := by
  have hd := ((Real.hasDerivAt_arctan (scale*v t)).comp t
    ((v_deriv t h).const_mul scale)).const_mul (2:ℝ)
  change HasDerivAt angle
    (2*(1/(1+(scale*v t)^2)*(scale*(v t*S t*f (t^5)^5/(2*f t))))) t at hd
  refine hd.congr_deriv ?_
  field_simp [(f_pos_dom t h).ne',
    show (1+(scale*v t)^2 : ℝ) ≠ 0 by positivity] <;> ring

/-- The denominator after the double-arctangent substitution is positive
on the entire positive nome interval, not merely on a monotonicity branch
cut off at a special nome. -/
private theorem angle_root (t : ℝ) (h : domain t) :
    Real.sqrt (1-modulus*Real.sin (angle t)^2) =
      w t*S t/(1+(scale*v t)^2) := by
  let x : ℝ := scale*v t
  have hd : 0 < 1+x^2 := by positivity
  have hs : Real.sin (angle t)^2 = 4*x^2/(1+x^2)^2 := by
    change Real.sin (2*Real.arctan x)^2 = _
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_sq_arctan,
      Real.cos_sq_arctan]
    field_simp [hd.ne'] <;> ring
  have hx : x^2 = scale^2*w t := by
    dsimp only [x]
    rw [mul_pow, v_sq t h]
  have hcross : 4*modulus*scale^2 = 2*scale^2-22 := by
    rw [modulus_formula]
    field_simp [scale_pos.ne'] <;> ring
  have hpoly : (1+x^2)^2-4*modulus*x^2 =
      1+22*w t+125*(w t)^2 := by
    calc
      _ = 1+(2*scale^2-4*modulus*scale^2)*w t+scale^4*(w t)^2 := by
        rw [hx]
        ring
      _ = _ := by rw [hcross, scale_four]; ring
  have hws : (w t*S t)^2 = 1+22*w t+125*(w t)^2 := by
    rw [mul_pow, S_sq t h]
    field_simp [(w_pos t h).ne'] <;> ring
  have hr : 1-modulus*Real.sin (angle t)^2 =
      (w t*S t/(1+x^2))^2 := by
    rw [hs, div_pow, hws]
    apply (eq_div_iff (pow_ne_zero 2 hd.ne')).2
    calc
      _ = (1+x^2)^2-4*modulus*x^2 := by field_simp [hd.ne'] <;> ring
      _ = _ := hpoly
  change Real.sqrt (1-modulus*Real.sin (angle t)^2) = w t*S t/(1+x^2)
  rw [hr, Real.sqrt_sq (div_nonneg
    (mul_nonneg (w_pos t h).le (S_pos t h).le) hd.le)]

private theorem primitive_deriv (t : ℝ) (h : domain t) :
    HasDerivAt primitive (scale*(f t^2*f (t^5)^2/Real.sqrt t)) t := by
  have hi := intervalIntegral.integral_hasDerivAt_right
    (ell_cont.intervalIntegrable 0 (angle t))
    (ell_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
    ell_cont.continuousAt
  have hd := hi.comp t (angle_deriv t h)
  change HasDerivAt primitive
    (ellKernel (angle t)*(scale*v t*S t*f (t^5)^5/
      (f t*(1+(scale*v t)^2)))) t at hd
  refine hd.congr_deriv ?_
  unfold ellKernel
  rw [angle_root t h]
  calc
    _ = scale*(f (t^5)^5/f t)/v t := by
      rw [← v_sq t h]
      field_simp [(v_pos t h).ne', (S_pos t h).ne', (f_pos_dom t h).ne',
        show (1+(scale*v t)^2 : ℝ) ≠ 0 by positivity] <;> ring
    _ = _ := by
      unfold v
      field_simp [(Real.sqrt_pos.2 h.1).ne', (f_pos_dom t h).ne',
        (f_pos_dom _ (fifth_domain t h)).ne'] <;> ring

/-! ## Endpoint integrability and the fundamental theorem. -/

private theorem kernel_integrable (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => f t^2*f (t^5)^2/Real.sqrt t)
      volume 0 q := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-1/2:ℝ)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc : ContinuousOn (fun t : ℝ => f t^2*f (t^5)^2) (uIcc 0 q) := by
    rw [uIcc_of_le hq0]
    intro t ht
    have h0 : 0 ≤ t := ht.1
    have h1 : t < 1 := ht.2.trans_lt hq1
    have ha := f_cont t (abs_disk t h0 h1)
    have h5 : |t^5| < 1 :=
      abs_disk _ (pow_nonneg h0 _) (pow_lt_one₀ h0 h1 (by decide))
    have hp : ContinuousAt (fun x : ℝ => x^5) t := continuousAt_id.pow 5
    have hb : ContinuousAt (fun x : ℝ => f (x^5)) t :=
      (f_cont (t^5) h5).comp_of_eq hp rfl
    exact ((ha.pow 2).mul (hb.pow 2)).continuousWithinAt
  apply (hr.continuousOn_mul hc).congr
  intro t ht
  rw [uIoc_of_le hq0] at ht
  change f t^2*f (t^5)^2*t^(-1/2:ℝ) = f t^2*f (t^5)^2/Real.sqrt t
  rw [show (-1/2:ℝ) = -(1/2) by ring, Real.rpow_neg ht.1.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private theorem primitive_cont (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ContinuousOn primitive (Icc 0 q) := by
  intro t ht
  have hv := v_cont t ht.1 (ht.2.trans_lt hq1)
  have hs : ContinuousAt (fun x : ℝ => scale*v x) t :=
    continuousAt_const.mul hv
  have ha : ContinuousAt angle t :=
    continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp hs)
  have hi := intervalIntegral.integral_hasDerivAt_right
    (ell_cont.intervalIntegrable 0 (angle t))
    (ell_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
    ell_cont.continuousAt
  exact (hi.continuousAt.comp ha).continuousWithinAt

private theorem primitive_zero : primitive 0 = 0 := by
  simp [primitive, angle, v]

private theorem scaled_integral (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    scale * (∫ t in (0:ℝ)..q, f t^2*f (t^5)^2/Real.sqrt t) =
      primitive q := by
  have hi := kernel_integrable q hq0 hq1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq0
    (primitive_cont q hq0 hq1)
    (fun t ht => primitive_deriv t ⟨ht.1, ht.2.trans hq1⟩)
    (hi.const_mul scale)
  rwa [intervalIntegral.integral_const_mul, primitive_zero, sub_zero] at h

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)
theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 q ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) = ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) 0 (2 * Real.arctan (Real.rpow 5 (3 / 4 : ℝ) * Real.sqrt q * ch15F (q ^ 5) ^ 3 / ch15F q ^ 3)) := by
  refine ⟨kernel_integrable q hq0 hq1, ?_⟩
  change scale * (∫ t in (0:ℝ)..q, f t^2*f (t^5)^2/Real.sqrt t) =
    ch15Elliptic modulus 0
      (2 * Real.arctan (scale * Real.sqrt q * f (q^5)^3 / f q^3))
  have he : angle q =
      2 * Real.arctan (scale * Real.sqrt q * f (q^5)^3 / f q^3) := by
    unfold angle v
    exact congrArg (fun a : ℝ => 2*Real.arctan a) (by ring)
  rw [← he]
  exact scaled_integral q hq0 hq1