-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_5_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:03:28.156397+00:00
-- url     : https://prove2.me/submissions/5d5bf189-943a-4f18-9810-036b15594eb7

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_5_1_c`

Title: A second order-five elliptic representation c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.5.1, p. 339, eq. (15.5.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section

/-! Local reproductions of the reciprocal product and derivative proofs in
RNotes.PartI.Chapter15.Entry_15_6_3 at the pinned source commit. No reliance
on inaccessible private declarations or unfinished P2M entries. -/

private theorem disk {q : ℝ} (hq : domain q) : ‖(q : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1] using hq.2

private theorem domPow {q : ℝ} (hq : domain q) : domain (q^5) :=
  ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (by decide)⟩

private theorem f_cast {q : ℝ} (hq : domain q) :
    (f q : ℂ) = qPochhammerInfinity (q:ℂ) (q:ℂ) := by
  have he := qPochR_cast q q (by simpa [abs_of_pos hq.1] using hq.2)
  change (RNotes.PartI.Chapter02.qPochR q q : ℂ) =
    qPochhammerInfinity (q:ℂ) (q:ℂ) at he
  unfold f
  rw [← he]
  simp

private theorem f_pos {q : ℝ} (hq : domain q) : 0 < f q := by
  have ha : |q| < 1 := by simpa [abs_of_pos hq.1] using hq.2
  have he := congrArg Complex.re (qPochR_cast q q ha)
  have he' : RNotes.PartI.Chapter02.qPochR q q = f q := by
    simpa [f] using he
  rw [← he']
  exact RNotes.PartI.Chapter02.qPochR_pos q q ha ha

private theorem U_eq (z : ℂ) : U z = rrUnitC z := by
  simp [U, residueProduct, rrUnitC]

private theorem U_cast {q : ℝ} (hq : domain q) :
    (rrUnitR q : ℂ) = U (q:ℂ) := by
  rw [U_eq]
  exact rrUnitR_cast q (by simpa [abs_of_pos hq.1] using hq.2)

private theorem u_as (q : ℝ) : u q = q^((1:ℝ)/5) * (U (q:ℂ)).re := by
  simp only [u, U, residueProduct, pow_one] <;> rfl

private theorem u_pos {q : ℝ} (hq : domain q) : 0 < u q := by
  rw [u_as, ← U_cast hq, Complex.ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos hq.1 _)
    (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2))

private theorem root_dom {q : ℝ} (hq : domain q) : domain (q^((1:ℝ)/5)) :=
  ⟨Real.rpow_pos_of_pos hq.1 _, Real.rpow_lt_one hq.1.le hq.2 (by norm_num)⟩

private theorem root_pow {q : ℝ} (hq : domain q) :
    (q^((1:ℝ)/5))^5 = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.1.le]
  norm_num

private theorem mu_pos {q : ℝ} (hq : domain q) : 0 < mu q := by
  unfold mu
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hq.1 _) (f_pos (domPow hq)))
    (f_pos (root_dom hq))

-- The first-power reciprocal relation, not the fifth-power relation.
private theorem mu_eq {q : ℝ} (hq : domain q) :
    (mu q)⁻¹ = (u q)⁻¹ - 1 - u q := by
  let r : ℝ := q^((1:ℝ)/5)
  have hr : domain r := root_dom hq
  have hr5 : r^5 = q := root_pow hq
  have hr25 : r^25 = q^5 := by
    rw [show (25:ℕ) = 5*5 by decide, pow_mul, hr5]
  have hc := reciprocal_identity (r:ℂ) (disk hr)
  change qPochhammerInfinity (r:ℂ) (r:ℂ) =
    qPochhammerInfinity ((r:ℂ)^25) ((r:ℂ)^25) *
      (1/U ((r:ℂ)^5) - (r:ℂ) - (r:ℂ)^2*U ((r:ℂ)^5)) at hc
  rw [← Complex.ofReal_pow, hr25, ← Complex.ofReal_pow, hr5,
    ← f_cast hr, ← f_cast (domPow hq), ← U_cast hq] at hc
  have he : f r = f (q^5) * (1/rrUnitR q-r-r^2*rrUnitR q) := by
    exact_mod_cast hc
  have hu : u q = r*rrUnitR q := by
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
  have hr0 := hr.1.ne'
  have hf0 := (f_pos hr).ne'
  have hf5 := (f_pos (domPow hq)).ne'
  have hU0 := (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2)).ne'
  calc
    (mu q)⁻¹ = f r/(r*f (q^5)) := by
      change (r*f (q^5)/f r)⁻¹ = _
      field_simp [hr0,hf0,hf5] <;> ring
    _ = (u q)⁻¹-1-u q := by
      rw [he, hu]
      field_simp [hr0,hf5,hU0] <;> ring

private def K (q : ℝ) : ℝ := f q^5/(q*f (q^5))
private def dU (q : ℝ) : ℝ := u q*K q/5
private theorem U_real_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt (fun t : ℝ => (U (t:ℂ)).re)
      ((rrUnitR q)*(f q^5/f (q^5)-1)/(5*q)) q := by
  let C := RNotes.PartI.Chapter03.C
  have hC (z : ℂ) (hz : ‖z‖ < 1) : C z = 1/U z := by
    change 1/RNotes.PartI.Chapter03.F z = _
    rw [F_eq_rrUnitC z hz, ← U_eq z]
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.1.ne'
  have hU := U_ne_zero (q:ℂ) (disk hq)
  obtain ⟨c,hd,he⟩ := RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 (q:ℂ) (disk hq)
  change HasDerivAt C c (q:ℂ) at hd
  change 5*(q:ℂ)*c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
    qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ) at he
  have hc0 : C (q:ℂ) ≠ 0 := by rw [hC _ (disk hq)]; exact div_ne_zero one_ne_zero hU
  have hnear : ∀ᶠ z : ℂ in 𝓝 (q:ℂ), ‖z‖ < 1 :=
    (continuousAt_id.norm.tendsto.eventually (isOpen_Iio.mem_nhds (disk hq)))
  have heq : U =ᶠ[𝓝 (q:ℂ)] (fun z => (C z)⁻¹) := by
    filter_upwards [hnear] with z hz
    rw [hC z hz]
    simp
  have hder : HasDerivAt U (-c/(C (q:ℂ))^2) (q:ℂ) := by
    exact (hd.inv hc0).congr_of_eventuallyEq heq
  have hc : c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
        qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ)/(5*(q:ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) hqC)).2
    linear_combination he
  have hval : -c/(C (q:ℂ))^2 =
      ((rrUnitR q*(f q^5/f (q^5)-1)/(5*q) : ℝ):ℂ) := by
    rw [hc, hC _ (disk hq), ← Complex.ofReal_pow, ← f_cast hq,
      ← f_cast (domPow hq), ← U_cast hq]
    push_cast
    have hU' : (rrUnitR q:ℂ) ≠ 0 := by rwa [U_cast hq]
    field_simp [hqC, hU', show (f (q^5):ℂ) ≠ 0 by exact_mod_cast (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hder
  simpa only [Complex.ofReal_re] using hder.real_of_complex

private theorem u_deriv {q : ℝ} (hq : domain q) : HasDerivAt u (dU q) q := by
  have hr : HasDerivAt (fun t : ℝ => t^((1:ℝ)/5))
      ((1/5)*q^((1:ℝ)/5-1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.1.ne')
  have hd := hr.mul (U_real_deriv hq)
  have hf : u = ((fun t : ℝ => t^((1:ℝ)/5)) *
      (fun t : ℝ => (U (t:ℂ)).re)) := by
    funext t
    exact u_as t
  rw [← hf] at hd
  have hval : (1/5)*q^((1:ℝ)/5-1)*(U (q:ℂ)).re +
      q^((1:ℝ)/5)*(rrUnitR q*(f q^5/f (q^5)-1)/(5*q)) = dU q := by
    rw [Real.rpow_sub hq.1, Real.rpow_one, ← U_cast hq, Complex.ofReal_re]
    unfold dU K
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
    field_simp [hq.1.ne', (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hd
  exact hd

private theorem dom_near {q : ℝ} (hq : domain q) :
    ∀ᶠ t : ℝ in 𝓝 q, domain t := isOpen_Ioo.mem_nhds hq

private theorem mu_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt mu ((mu q)^2*(u q+(u q)⁻¹)*K q/5) q := by
  let g : ℝ → ℝ := fun t => (u t)⁻¹-1-u t
  have hu := u_deriv hq
  have hg : HasDerivAt g (-dU q/(u q)^2-dU q) q :=
    (((hu.inv (u_pos hq).ne').sub_const 1).sub hu)
  have hgval : g q = (mu q)⁻¹ := (mu_eq hq).symm
  have hg0 : g q ≠ 0 := by rw [hgval]; exact inv_ne_zero (mu_pos hq).ne'
  have he : mu =ᶠ[𝓝 q] (fun t => (g t)⁻¹) := by
    filter_upwards [dom_near hq] with t ht
    change mu t = ((u t)⁻¹-1-u t)⁻¹
    rw [← mu_eq ht, inv_inv]
  have hd : HasDerivAt mu (-(-dU q/(u q)^2-dU q)/(g q)^2) q :=
    (hg.inv hg0).congr_of_eventuallyEq he
  have hval : -(-dU q/(u q)^2-dU q)/(g q)^2 =
      (mu q)^2*(u q+(u q)⁻¹)*K q/5 := by
    rw [hgval]
    unfold dU
    field_simp [(u_pos hq).ne', (mu_pos hq).ne'] <;> ring
  rwa [hval] at hd


/-! ## Analytic data up to the closed left endpoint. -/

private theorem f_eq_platform : ch15F = f := rfl

private theorem abs_disk (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    |t| < 1 := by rwa [abs_of_nonneg h0]

private theorem f_pos_closed (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < f t := by
  have ha := abs_disk t h0 h1
  have he := congrArg Complex.re (qPochR_cast t t ha)
  have he' : RNotes.PartI.Chapter02.qPochR t t = f t := by
    simpa [f] using he
  rw [← he']
  exact RNotes.PartI.Chapter02.qPochR_pos t t ha ha

private theorem f_cont_closed (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt f t := by
  have hn : ‖(t:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_disk t h0 h1
  have hd := RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn
  exact hd.real_of_complex.continuousAt

private theorem root_cont (t : ℝ) :
    ContinuousAt (fun x : ℝ => x^((1:ℝ)/5)) t :=
  Real.continuousAt_rpow_const t _ (Or.inr (by norm_num))

private theorem f_root_pos (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < f (t^((1:ℝ)/5)) :=
  f_pos_closed _ (Real.rpow_nonneg h0 _) (Real.rpow_lt_one h0 h1 (by norm_num))

private theorem f_fifth_pos (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < f (t^5) :=
  f_pos_closed _ (pow_nonneg h0 _) (pow_lt_one₀ h0 h1 (by decide))

private theorem f_root_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt (fun x : ℝ => f (x^((1:ℝ)/5))) t := by
  have hc := f_cont_closed (t^((1:ℝ)/5)) (Real.rpow_nonneg h0 _)
    (Real.rpow_lt_one h0 h1 (by norm_num))
  exact hc.comp_of_eq (root_cont t) rfl

private theorem f_fifth_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt (fun x : ℝ => f (x^5)) t := by
  have hc := f_cont_closed (t^5) (pow_nonneg h0 _)
    (pow_lt_one₀ h0 h1 (by decide))
  have hp : ContinuousAt (fun x : ℝ => x^5) t := continuousAt_id.pow 5
  exact hc.comp_of_eq hp rfl

private theorem mu_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 ≤ mu t := by
  unfold mu
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg h0 _)
    (f_fifth_pos t h0 h1).le) (f_root_pos t h0 h1).le

private def v (t : ℝ) : ℝ := Real.sqrt (mu t)

private def S (t : ℝ) : ℝ := u t + (u t)⁻¹

private theorem v_pos (t : ℝ) (h : domain t) : 0 < v t :=
  Real.sqrt_pos.2 (mu_pos h)

private theorem v_sq_closed (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    v t^2 = mu t :=
  Real.sq_sqrt (mu_nonneg t h0 h1)

private theorem v_sq (t : ℝ) (h : domain t) : v t^2 = mu t :=
  v_sq_closed t h.1.le h.2

private theorem S_pos (t : ℝ) (h : domain t) : 0 < S t :=
  add_pos (u_pos h) (inv_pos.mpr (u_pos h))

private theorem S_sq (t : ℝ) (h : domain t) :
    S t^2 = (1+(mu t)⁻¹)^2+4 := by
  have hm : u t * (u t)⁻¹ = 1 := mul_inv_cancel₀ (u_pos h).ne'
  calc
    S t^2 = ((u t)⁻¹-u t)^2+4 := by
      unfold S
      linear_combination 4*hm
    _ = _ := by
      have he : (u t)⁻¹-u t = 1+(mu t)⁻¹ := by
        linarith only [mu_eq h]
      rw [he]

private theorem muS_sq (t : ℝ) (h : domain t) :
    (mu t*S t)^2 = 1+2*mu t+5*(mu t)^2 := by
  rw [mul_pow, S_sq t h]
  field_simp [(mu_pos h).ne'] <;> ring

private theorem v_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt v t := by
  have hm : ContinuousAt mu t := by
    unfold mu
    exact ((root_cont t).mul (f_fifth_cont t h0 h1)).div
      (f_root_cont t h0 h1) (f_root_pos t h0 h1).ne'
  exact Real.continuous_sqrt.continuousAt.comp hm

private theorem v_exp (t : ℝ) (h0 : 0 ≤ t) :
    v t = t^((1:ℝ)/10) * Real.sqrt (f (t^5)/f (t^((1:ℝ)/5))) := by
  have hp : Real.sqrt (t^((1:ℝ)/5)) = t^((1:ℝ)/10) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
    norm_num
  have hm : mu t = t^((1:ℝ)/5)*f (t^5)/f (t^((1:ℝ)/5)) := rfl
  unfold v
  rw [hm, show t^((1:ℝ)/5)*f (t^5)/f (t^((1:ℝ)/5)) =
    t^((1:ℝ)/5)*(f (t^5)/f (t^((1:ℝ)/5))) by ring]
  rw [Real.sqrt_mul (Real.rpow_nonneg h0 _) _, hp]

private theorem v_deriv (t : ℝ) (h : domain t) :
    HasDerivAt v (1/(2*v t)*((mu t)^2*S t*K t/5)) t := by
  have hd := (Real.hasDerivAt_sqrt (mu_pos h).ne').comp t (mu_deriv h)
  exact hd

/-! ## Constants and rational transformation of the elliptic kernel. -/

private def scale155c : ℝ := Real.rpow 5 (3/4:ℝ)

private def pref155c : ℝ := Real.rpow 5 (-3/4:ℝ)

private def modulus155c : ℝ :=
  ch15Epsilon^5 * Real.rpow 5 (-3/2:ℝ)

private theorem scale_pos : 0 < scale155c :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem scale_sq_rpow : scale155c^2 = Real.rpow 5 (3/2:ℝ) := by
  change ((5:ℝ)^(3/4:ℝ))^2 = (5:ℝ)^(3/2:ℝ)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5) (3/4:ℝ) 2]
  norm_num

private theorem scale_sq : scale155c^2 = 5*Real.sqrt 5 := by
  rw [scale_sq_rpow]
  change (5:ℝ)^(3/2:ℝ) = 5*Real.sqrt 5
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ) < 5), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private theorem scale_four : scale155c^4 = 125 := by
  calc
    scale155c^4 = (scale155c^2)^2 := by ring
    _ = 125 := by
      rw [scale_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
      norm_num

private theorem scale_sq_gt : 11 < scale155c^2 := by
  by_contra! h
  have hh := pow_le_pow_left₀ (sq_nonneg scale155c) h 2
  have he : (scale155c^2)^2 = 125 := by
    calc
      _ = scale155c^4 := by ring
      _ = _ := scale_four
  rw [he] at hh
  norm_num at hh

private theorem eps_fifth : ch15Epsilon^5 = (11+5*Real.sqrt 5)/2 := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  unfold ch15Epsilon
  linear_combination
    ((Real.sqrt (5:ℝ))^3+5*(Real.sqrt (5:ℝ))^2+
      15*Real.sqrt 5+35)/32 * hs

private theorem modulus_formula :
    modulus155c = (11+scale155c^2)/(2*scale155c^2) := by
  have hp : (5:ℝ)^(3/2:ℝ) = scale155c^2 := scale_sq_rpow.symm
  change ch15Epsilon^5 * (5:ℝ)^(-3/2:ℝ) = _
  rw [eps_fifth, show (-3/2:ℝ) = -(3/2) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5) (3/2:ℝ), hp, ← scale_sq]
  field_simp [scale_pos.ne'] <;> ring

private theorem modulus_pos : 0 < modulus155c := by
  rw [modulus_formula]
  exact div_pos (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _))
    (mul_pos (by norm_num) (pow_pos scale_pos 2))

private theorem modulus_lt_one : modulus155c < 1 := by
  rw [modulus_formula]
  apply (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos scale_pos 2))).2
  linarith only [scale_sq_gt]

private theorem scale_pref :
    (1/Real.sqrt 5)*(scale155c/5) = pref155c := by
  change (1/Real.sqrt 5)*(scale155c/5) = (5:ℝ)^(-3/4:ℝ)
  rw [show (-3/4:ℝ) = -(3/4) by ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5)]
  change (1/Real.sqrt 5)*(scale155c/5) = scale155c⁻¹
  have hs : Real.sqrt (5:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hs, scale_pos.ne'] <;> nlinarith only [scale_sq]

private def dpoly (z : ℝ) : ℝ := 1-2*z+5*z^2

private def denpoly (z : ℝ) : ℝ :=
  (1+5*z)^2+scale155c^2*z*(1+z)^2

private theorem dpoly_pos (z : ℝ) : 0 < dpoly z := by
  unfold dpoly
  nlinarith only [sq_nonneg (z-1/5)]

private theorem denpoly_pos (z : ℝ) (hz : 0 ≤ z) : 0 < denpoly z := by
  have hd : 0 < 1+5*z := by linarith
  unfold denpoly
  exact add_pos_of_pos_of_nonneg (pow_pos hd _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) hz) (sq_nonneg _))

private theorem den_identity (z : ℝ) :
    denpoly z^2 - 4*modulus155c*scale155c^2*z*(1+z)^2*(1+5*z)^2 =
      dpoly z^2*(1+2*z+5*z^2) := by
  have hcross : 2*scale155c^2-4*modulus155c*scale155c^2 = -22 := by
    rw [modulus_formula]
    field_simp [scale_pos.ne'] <;> ring
  calc
    _ = (1+5*z)^4+(2*scale155c^2-4*modulus155c*scale155c^2)*
        z*(1+z)^2*(1+5*z)^2+scale155c^4*z^2*(1+z)^4 := by
      unfold denpoly
      ring
    _ = _ := by
      rw [hcross, scale_four]
      unfold dpoly
      ring

private def arg155 (r : ℝ) : ℝ :=
  scale155c*r*(1+r^2)/(1+5*r^2)

private def angleV (r : ℝ) : ℝ := 2*Real.arctan (arg155 r)

private def angle (t : ℝ) : ℝ := angleV (v t)

private def ellKernel (x : ℝ) : ℝ :=
  1/Real.sqrt (1-modulus155c*Real.sin x^2)

private def primitive (t : ℝ) : ℝ :=
  (1/Real.sqrt 5)*(∫ x in (0:ℝ)..angle t, ellKernel x)

private theorem ell_rad_pos (x : ℝ) : 0 < 1-modulus155c*Real.sin x^2 := by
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

private theorem arg_one_sq (r : ℝ) :
    1+arg155 r^2 = denpoly (r^2)/(1+5*r^2)^2 := by
  have hn : (1+5*r^2 : ℝ) ≠ 0 := by positivity
  unfold arg155 denpoly
  field_simp [hn] <;> ring

private theorem arg_deriv (r : ℝ) :
    HasDerivAt arg155 (scale155c*dpoly (r^2)/(1+5*r^2)^2) r := by
  have hi := hasDerivAt_id r
  have hn : HasDerivAt (fun x : ℝ => scale155c*x*(1+x^2))
      (scale155c*(1+3*r^2)) r := by
    have hd := (hi.const_mul scale155c).mul
      ((hasDerivAt_const r (1:ℝ)).add (hi.pow 2))
    change HasDerivAt (fun x : ℝ => scale155c*x*(1+x^2)) _ r at hd
    refine hd.congr_deriv ?_
    norm_num [id_eq] <;> ring
  have hb : HasDerivAt (fun x : ℝ => 1+5*x^2) (10*r) r := by
    have hd := (hasDerivAt_const r (1:ℝ)).add ((hi.pow 2).const_mul (5:ℝ))
    change HasDerivAt (fun x : ℝ => 1+5*x^2) _ r at hd
    refine hd.congr_deriv ?_
    norm_num [id_eq] <;> ring
  have hh := hn.div hb (by positivity : (1+5*r^2 : ℝ) ≠ 0)
  change HasDerivAt arg155 _ r at hh
  refine hh.congr_deriv ?_
  unfold dpoly
  field_simp [show (1+5*r^2 : ℝ) ≠ 0 by positivity] <;> ring

private theorem angleV_deriv (r : ℝ) :
    HasDerivAt angleV (2*scale155c*dpoly (r^2)/denpoly (r^2)) r := by
  have hd := ((Real.hasDerivAt_arctan (arg155 r)).comp r
    (arg_deriv r)).const_mul (2:ℝ)
  change HasDerivAt angleV
    (2*(1/(1+arg155 r^2)*(scale155c*dpoly (r^2)/(1+5*r^2)^2))) r at hd
  refine hd.congr_deriv ?_
  rw [arg_one_sq]
  field_simp [(denpoly_pos (r^2) (sq_nonneg r)).ne',
    show (1+5*r^2 : ℝ) ≠ 0 by positivity] <;> ring

private theorem angle_rad (r : ℝ) :
    1-modulus155c*Real.sin (angleV r)^2 =
      dpoly (r^2)^2*(1+2*r^2+5*(r^2)^2)/(denpoly (r^2))^2 := by
  have hd : 0 < denpoly (r^2) := denpoly_pos _ (sq_nonneg r)
  have hn : (1+5*r^2 : ℝ) ≠ 0 := by positivity
  have hs : Real.sin (angleV r)^2 =
      4*arg155 r^2/(1+arg155 r^2)^2 := by
    unfold angleV
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_sq_arctan,
      Real.cos_sq_arctan]
    field_simp [show (1+arg155 r^2 : ℝ) ≠ 0 by positivity] <;> ring
  have hs' : Real.sin (angleV r)^2 =
      4*scale155c^2*r^2*(1+r^2)^2*(1+5*r^2)^2/(denpoly (r^2))^2 := by
    rw [hs, arg_one_sq]
    unfold arg155
    field_simp [hd.ne', hn] <;> ring
  rw [hs']
  apply (eq_div_iff (pow_ne_zero 2 hd.ne')).2
  calc
    _ = denpoly (r^2)^2 -
        4*modulus155c*scale155c^2*r^2*(1+r^2)^2*(1+5*r^2)^2 := by
      field_simp [hd.ne'] <;> ring
    _ = _ := den_identity (r^2)

private theorem angle_root (t : ℝ) (h : domain t) :
    Real.sqrt (1-modulus155c*Real.sin (angle t)^2) =
      dpoly (mu t)*(mu t*S t)/denpoly (mu t) := by
  have hd := denpoly_pos (mu t) (mu_pos h).le
  have hp := dpoly_pos (mu t)
  have hr := angle_rad (v t)
  rw [v_sq t h, ← muS_sq t h] at hr
  change 1-modulus155c*Real.sin (angle t)^2 =
    dpoly (mu t)^2*(mu t*S t)^2/(denpoly (mu t))^2 at hr
  have he : 1-modulus155c*Real.sin (angle t)^2 =
      (dpoly (mu t)*(mu t*S t)/denpoly (mu t))^2 := by
    simp only [hr, div_pow, mul_pow]
  rw [he, Real.sqrt_sq (div_nonneg
    (mul_nonneg hp.le (mul_nonneg (mu_pos h).le (S_pos t h).le)) hd.le)]

/-! ## Match the literal singular kernel and assemble the integral. -/

private def kernel (t : ℝ) : ℝ :=
  f t^5/(Real.sqrt (f (t^((1:ℝ)/5))*f (t^5))*t^((9:ℝ)/10))

private theorem vK_eq (t : ℝ) (h : domain t) : v t*K t = kernel t := by
  have hb := f_pos (domPow h)
  have hc := f_pos (root_dom h)
  have hp := Real.rpow_pos_of_pos h.1 (9/10:ℝ)
  have hs := Real.sqrt_pos.2 (mul_pos hc hb)
  have hpow : t^((1:ℝ)/10)*t^((9:ℝ)/10) = t := by
    rw [← Real.rpow_add h.1,
      show (1/10:ℝ)+(9/10:ℝ) = 1 by norm_num, Real.rpow_one]
  have hroot :
      Real.sqrt (f (t^5)/f (t^((1:ℝ)/5)))*
        Real.sqrt (f (t^((1:ℝ)/5))*f (t^5)) = f (t^5) := by
    rw [← Real.sqrt_mul (div_nonneg hb.le hc.le)]
    have he : f (t^5)/f (t^((1:ℝ)/5))*
        (f (t^((1:ℝ)/5))*f (t^5)) = f (t^5)^2 := by
      field_simp [hc.ne'] <;> ring
    rw [he, Real.sqrt_sq hb.le]
  unfold kernel
  apply (eq_div_iff (mul_ne_zero hs.ne' hp.ne')).2
  rw [v_exp t h.1.le, K]
  calc
    _ = f t^5*(t^((1:ℝ)/10)*t^((9:ℝ)/10))*
        (Real.sqrt (f (t^5)/f (t^((1:ℝ)/5)))*
          Real.sqrt (f (t^((1:ℝ)/5))*f (t^5)))/(t*f (t^5)) := by ring
    _ = _ := by
      rw [hpow, hroot]
      field_simp [h.1.ne', hb.ne'] <;> ring

private theorem primitive_deriv (t : ℝ) (h : domain t) :
    HasDerivAt primitive (pref155c*kernel t) t := by
  have ha : HasDerivAt angle
      ((2*scale155c*dpoly (v t^2)/denpoly (v t^2))*
        (1/(2*v t)*((mu t)^2*S t*K t/5))) t :=
    (angleV_deriv (v t)).comp t (v_deriv t h)
  have hi := intervalIntegral.integral_hasDerivAt_right
    (ell_cont.intervalIntegrable 0 (angle t))
    (ell_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
    ell_cont.continuousAt
  have hd := (hi.comp t ha).const_mul (1/Real.sqrt 5)
  change HasDerivAt primitive
    ((1/Real.sqrt 5)*(ellKernel (angle t)*
      ((2*scale155c*dpoly (v t^2)/denpoly (v t^2))*
        (1/(2*v t)*((mu t)^2*S t*K t/5))))) t at hd
  refine hd.congr_deriv ?_
  rw [v_sq t h]
  unfold ellKernel
  rw [angle_root t h]
  have hden := denpoly_pos (mu t) (mu_pos h).le
  have hdp := dpoly_pos (mu t)
  have hs : Real.sqrt (5:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  calc
    _ = (1/Real.sqrt 5)*(scale155c/5)*(mu t/v t*K t) := by
      field_simp [hden.ne', hdp.ne', (mu_pos h).ne',
        (v_pos t h).ne', (S_pos t h).ne', hs] <;> ring
    _ = (1/Real.sqrt 5)*(scale155c/5)*(v t*K t) := by
      rw [← v_sq t h]
      field_simp [(v_pos t h).ne'] <;> ring
    _ = _ := by rw [scale_pref, vK_eq t h]

private def kernelFactor (t : ℝ) : ℝ :=
  f t^5/Real.sqrt (f (t^((1:ℝ)/5))*f (t^5))

private theorem factor_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt kernelFactor t := by
  unfold kernelFactor
  have hd : ContinuousAt
      (fun x : ℝ => Real.sqrt (f (x^((1:ℝ)/5))*f (x^5))) t :=
    Real.continuous_sqrt.continuousAt.comp
      ((f_root_cont t h0 h1).mul (f_fifth_cont t h0 h1))
  have hn := (Real.sqrt_pos.2
    (mul_pos (f_root_pos t h0 h1) (f_fifth_pos t h0 h1))).ne'
  exact ((f_cont_closed t h0 h1).pow 5).div hd hn

private theorem kernel_integrable (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable kernel volume 0 q := by
  have hr : IntervalIntegrable (fun t : ℝ => t^(-9/10:ℝ)) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hc : ContinuousOn kernelFactor (uIcc 0 q) := by
    rw [uIcc_of_le hq0]
    intro t ht
    exact (factor_cont t ht.1 (ht.2.trans_lt hq1)).continuousWithinAt
  apply (hr.continuousOn_mul hc).congr
  intro t ht
  rw [uIoc_of_le hq0] at ht
  change kernelFactor t*t^(-9/10:ℝ) = kernel t
  rw [show (-9/10:ℝ) = -(9/10) by ring, Real.rpow_neg ht.1.le]
  unfold kernelFactor kernel
  calc
    _ = (f t^5/Real.sqrt (f (t^((1:ℝ)/5))*f (t^5)))/t^((9:ℝ)/10) := by
      simp only [div_eq_mul_inv]
    _ = _ := by rw [div_div]

private theorem primitive_cont (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ContinuousOn primitive (Icc 0 q) := by
  intro t ht
  have hv := v_cont t ht.1 (ht.2.trans_lt hq1)
  have ha : ContinuousAt angle t :=
    (angleV_deriv (v t)).continuousAt.comp hv
  have hi := intervalIntegral.integral_hasDerivAt_right
    (ell_cont.intervalIntegrable 0 (angle t))
    (ell_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
    ell_cont.continuousAt
  have hh : ContinuousAt (fun x : ℝ => ∫ y in (0:ℝ)..angle x, ellKernel y) t :=
    hi.continuousAt.comp ha
  exact (continuousAt_const.mul hh).continuousWithinAt

private theorem primitive_zero : primitive 0 = 0 := by
  have hm : mu 0 = 0 := by
    change (0:ℝ)^((1:ℝ)/5)*f ((0:ℝ)^5)/f ((0:ℝ)^((1:ℝ)/5)) = 0
    rw [Real.zero_rpow (by norm_num : (1/5:ℝ) ≠ 0)]
    simp
  simp [primitive, angle, angleV, arg155, v, hm]

private theorem scaled_integral (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    pref155c*(∫ t in (0:ℝ)..q, kernel t) = primitive q := by
  have hi := kernel_integrable q hq0 hq1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq0
    (primitive_cont q hq0 hq1)
    (fun t ht => primitive_deriv t ⟨ht.1, ht.2.trans hq1⟩)
    (hi.const_mul pref155c)
  rwa [intervalIntegral.integral_const_mul, primitive_zero, sub_zero] at h

private theorem ratio_eq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1+mu q)/(1+5*mu q) =
      (f (q^((1:ℝ)/5))+q^((1:ℝ)/5)*f (q^5))/
      (f (q^((1:ℝ)/5))+5*q^((1:ℝ)/5)*f (q^5)) := by
  have hc := f_root_pos q hq0 hq1
  have hb := f_fifth_pos q hq0 hq1
  have hr := Real.rpow_nonneg hq0 (1/5:ℝ)
  have hd : 0 < f (q^((1:ℝ)/5))+5*q^((1:ℝ)/5)*f (q^5) := by
    exact add_pos_of_pos_of_nonneg hc (mul_nonneg (mul_nonneg (by norm_num) hr) hb.le)
  have hmu : mu q = q^((1:ℝ)/5)*f (q^5)/f (q^((1:ℝ)/5)) := rfl
  have hnum : 1+mu q =
      (f (q^((1:ℝ)/5))+q^((1:ℝ)/5)*f (q^5))/f (q^((1:ℝ)/5)) := by
    rw [hmu]
    field_simp [hc.ne'] <;> ring
  have hden : 1+5*mu q =
      (f (q^((1:ℝ)/5))+5*q^((1:ℝ)/5)*f (q^5))/f (q^((1:ℝ)/5)) := by
    rw [hmu]
    field_simp [hc.ne'] <;> ring
  rw [hnum, hden]
  field_simp [hc.ne', hd.ne'] <;> ring

private theorem angle_eq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    angle q = 2*Real.arctan (scale155c*q^((1:ℝ)/10)*
      ((f (q^((1:ℝ)/5))+q^((1:ℝ)/5)*f (q^5))/
        (f (q^((1:ℝ)/5))+5*q^((1:ℝ)/5)*f (q^5)))*
      Real.sqrt (f (q^5)/f (q^((1:ℝ)/5)))) := by
  unfold angle angleV arg155
  rw [v_sq_closed q hq0 hq1]
  apply congrArg (fun x : ℝ => 2*Real.arctan x)
  calc
    _ = scale155c*v q*((1+mu q)/(1+5*mu q)) := by ring
    _ = _ := by rw [ratio_eq q hq0 hq1, v_exp q hq0]; ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative
theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 5 / (Real.sqrt (ch15F (Real.rpow t (1 / 5 : ℝ)) * ch15F (t ^ 5)) * Real.rpow t (9 / 10 : ℝ))) volume 0 q ∧
    Real.rpow 5 (-3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 5 / (Real.sqrt (ch15F (Real.rpow t (1 / 5 : ℝ)) * ch15F (t ^ 5)) * Real.rpow t (9 / 10 : ℝ))) = 1 / Real.sqrt 5 * ch15Elliptic (ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) 0 (2 * Real.arctan (Real.rpow 5 (3 / 4 : ℝ) * Real.rpow q (1 / 10 : ℝ) *
      ((ch15F (Real.rpow q (1 / 5 : ℝ)) + Real.rpow q (1 / 5 : ℝ) * ch15F (q ^ 5)) /
        (ch15F (Real.rpow q (1 / 5 : ℝ)) + 5 * Real.rpow q (1 / 5 : ℝ) * ch15F (q ^ 5))) *
      Real.sqrt (ch15F (q ^ 5) / ch15F (Real.rpow q (1 / 5 : ℝ))))) := by
  rw [f_eq_platform]
  refine ⟨kernel_integrable q hq0 hq1, ?_⟩
  change pref155c*(∫ t in (0:ℝ)..q, kernel t) =
    (1/Real.sqrt 5)*ch15Elliptic modulus155c 0
      (2*Real.arctan (scale155c*q^((1:ℝ)/10)*
        ((f (q^((1:ℝ)/5))+q^((1:ℝ)/5)*f (q^5))/
          (f (q^((1:ℝ)/5))+5*q^((1:ℝ)/5)*f (q^5)))*
        Real.sqrt (f (q^5)/f (q^((1:ℝ)/5)))))
  rw [← angle_eq q hq0 hq1]
  exact scaled_integral q hq0 hq1