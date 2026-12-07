-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_bulk_profile_properties
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T19:38:28.925767+00:00
-- url     : https://prove2.me/submissions/2849da83-332b-461e-9186-15cfa33c5123

import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Mathlib
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq
import Theorems.hex_37.hex_ed.Thm_QuantumLTF_Membership_Supplement_midpoint_chain_second_derivative
import Theorems.hex_fe.hex_83.Thm_QuantumLTF_Membership_Supplement_qht_hermite_bulk_ode
import Theorems.hex_4f.hex_42.Thm_QuantumLTF_Membership_Supplement_qht_hermite_position_moment
import Theorems.hex_df.hex_bc.Thm_QuantumLTF_Membership_Supplement_qht_hermite_rotating_frame_bound
import Theorems.hex_7a.hex_72.Thm_QuantumLTF_Membership_Supplement_qht_wave_hasDerivAt
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral
open Set
set_option autoImplicit false
set_option maxHeartbeats 850000

private noncomputable def bulkP (lam x : ℝ) : ℝ := Real.sqrt (lam-x^2/4)
private noncomputable def bulkP₁ (lam x : ℝ) : ℝ := -x/(4*bulkP lam x)
private noncomputable def bulkP₂ (lam x : ℝ) : ℝ :=
  -1/(4*bulkP lam x)-x^2/(16*(bulkP lam x)^3)

private noncomputable def bulkAngle (lam x : ℝ) : ℝ :=
  x/2*bulkP lam x+lam*Real.arcsin (x/(2*Real.sqrt lam))

private theorem p_pos {lam x : ℝ} (hlam : 0 < lam) (hx : |x| ≤ (9/5)*Real.sqrt lam) :
    (2/5)*Real.sqrt lam ≤ bulkP lam x := by
  have H := mul_self_le_mul_self (abs_nonneg x) hx
  rw [← pow_two,← pow_two,sq_abs,mul_pow,Real.sq_sqrt hlam.le] at H
  unfold bulkP
  apply (Real.le_sqrt (by positivity) (by nlinarith)).mpr
  rw [mul_pow,Real.sq_sqrt hlam.le]
  nlinarith

private theorem p_hasDeriv {lam x : ℝ} (h : 0 < lam-x^2/4) :
    HasDerivAt (bulkP lam) (bulkP₁ lam x) x := by
  have H := (((hasDerivAt_id x).pow 2).div_const 4).const_sub lam
  have HH := H.sqrt h.ne'
  unfold bulkP₁ bulkP
  convert HH using 1 <;> try rfl
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,mul_one,Pi.pow_apply]
  ring

private theorem p₁_hasDeriv {lam x : ℝ} (h : 0 < lam-x^2/4) :
    HasDerivAt (bulkP₁ lam) (bulkP₂ lam x) x := by
  have hp : bulkP lam x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have H := (hasDerivAt_id x).neg.div ((p_hasDeriv h).const_mul 4) (mul_ne_zero (by norm_num) hp)
  have HE : (-1*(4*bulkP lam x)-(-x)*(4*bulkP₁ lam x))/(4*bulkP lam x)^2 =
       bulkP₂ lam x := by
    unfold bulkP₁ bulkP₂
    field_simp [hp]
    ring
  exact HE ▸ H

private theorem angle_hasDeriv {lam x : ℝ} (hlam : 0 < lam) (h : 0 < lam-x^2/4) :
    HasDerivAt (bulkAngle lam) (bulkP lam x) x := by
  let c := Real.sqrt lam
  let p := bulkP lam x
  have hc : 0 < c := Real.sqrt_pos.mpr hlam
  have hp : 0 < p := Real.sqrt_pos.mpr h
  have hc₂ : c^2 = lam := Real.sq_sqrt hlam.le
  have hp₂ : p^2 = lam-x^2/4 := Real.sq_sqrt h.le
  have hx : |x| < 2*c := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,hc₂]
    nlinarith
  have hz : x/(2*c) ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · apply (lt_div_iff₀ (by positivity)).mpr
      linarith [(abs_lt.mp hx).1]
    · apply (div_lt_iff₀ (by positivity)).mpr
      linarith [(abs_lt.mp hx).2]
  have H := (Real.hasDerivAt_arcsin (ne_of_gt hz.1) (ne_of_lt hz.2)).comp x ((hasDerivAt_id x).div_const (2*c))
  have HH := (((hasDerivAt_id x).div_const 2).mul (p_hasDeriv h)).add (H.const_mul lam)
  have E : Real.sqrt (1-(x/(2*c))^2) = p/c := by
    have H' : 1-(x/(2*c))^2 = p^2/c^2 := by
      rw [hp₂,div_pow,mul_pow,hc₂]
      field_simp [hlam.ne']
      ring
    rw [H',Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hp.le,Real.sqrt_sq hc.le]
  simp only [id_eq,one_div] at HH
  have hE : (2:ℝ)⁻¹*p+x/2*bulkP₁ lam x+lam*((Real.sqrt (1-(x/(2*c))^2))⁻¹*(2*c)⁻¹) = p := by
    rw [E]
    unfold bulkP₁
    change (2:ℝ)⁻¹*p+x/2*(-x/(4*p))+lam*((p/c)⁻¹*(2*c)⁻¹) = p
    field_simp [hp.ne',hc.ne']
    nlinarith
  change HasDerivAt (bulkAngle lam) p x
  rw [← hE]
  exact HH

theorem oscillator_bulk_parameters (lam x : ℝ) (hlam : 0 < lam) (hx : |x| ≤ (9/5)*Real.sqrt lam) :
    (2/5)*Real.sqrt lam ≤ bulkP lam x ∧
    HasDerivAt (bulkP lam) (bulkP₁ lam x) x ∧
    HasDerivAt (bulkP₁ lam) (bulkP₂ lam x) x ∧
    HasDerivAt (bulkAngle lam) (bulkP lam x) x ∧
    |bulkP₂ lam x/(2*(bulkP lam x)^2) - 3*(bulkP₁ lam x)^2/(4*(bulkP lam x)^3)| ≤
      40/(Real.sqrt lam)^3 := by
  have H := mul_self_le_mul_self (abs_nonneg x) hx
  rw [← pow_two,← pow_two,sq_abs,mul_pow,Real.sq_sqrt hlam.le] at H
  have h : 0 < lam-x^2/4 := by nlinarith
  have hp := p_pos hlam hx
  let c := Real.sqrt lam
  let p := bulkP lam x
  have hc : 0 < c := Real.sqrt_pos.mpr hlam
  have hp' : 0 < p := (show 0 < (2/5)*c by positivity).trans_le hp
  have hc2 : c^2 = lam := Real.sq_sqrt hlam.le
  refine ⟨hp,p_hasDeriv h,p₁_hasDeriv h,angle_hasDeriv hlam h,?_⟩
  have E : bulkP₂ lam x/(2*(bulkP lam x)^2) - 3*(bulkP₁ lam x)^2/(4*(bulkP lam x)^3) =
       -(1/(8*p^3)+5*x^2/(64*p^5)) := by
    unfold bulkP₂ bulkP₁
    change (-1/(4*p)-x^2/(16*p^3))/(2*p^2)-3*(-x/(4*p))^2/(4*p^3) = _
    field_simp [hp'.ne']
    ring
  rw [E,abs_neg,abs_of_nonneg (by positivity)]
  have he (j : ℕ) : ((2/5)*c)^j ≤ p^j := pow_le_pow_left₀ (by positivity) hp _
  have hx₂ : x^2 ≤ 4*c^2 := by rw [hc2]; linarith
  calc
    _ ≤ 1/(8*((2/5)*c)^3)+5*(4*c^2)/(64*((2/5)*c)^5) := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (he 3) (by norm_num))
      · exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hx₂ (by norm_num))
          (by positivity)
          (mul_le_mul_of_nonneg_left (he 5) (by norm_num))
    _ ≤ _ := by
      rw [show 1/(8*((2/5)*c)^3)+5*(4*c^2)/(64*((2/5)*c)^5) = (16625/512:ℝ)/c^3 by
        field_simp [hc.ne']; ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
open Set Complex
set_option autoImplicit false
set_option maxHeartbeats 1500000

private noncomputable def bulkA (p f : ℝ → ℝ) (x : ℝ) : ℝ := Real.sqrt (p x)*f x

private noncomputable def bulkB (p p' f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f' x+(p' x/(2*p x))*f x)/Real.sqrt (p x)

private noncomputable def bulkE (p p' p'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  p'' x/(2*p x^2) - 3*(p' x)^2/(4*p x^3)

theorem oscillator_wkb_system (p p' p'' f f' : ℝ → ℝ) {x : ℝ} (hpos : 0 < p x)
    (hp : HasDerivAt p (p' x) x) (hpp : HasDerivAt p' (p'' x) x)
    (hf : HasDerivAt f (f' x) x) (hff : HasDerivAt f' (-(p x)^2*f x) x) :
    let w := fun x => (bulkA p f x:ℂ)+I*(bulkB p p' f f' x:ℂ)
    HasDerivAt w (-I*(p x:ℂ)*w x+I*(bulkE p p' p'' x:ℂ)*(w x).re) x := by
  intro w
  let c := Real.sqrt (p x)
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  have hc2 : c^2 = p x := Real.sq_sqrt hpos.le
  have hs : HasDerivAt (fun y => Real.sqrt (p y)) (p' x/(2*c)) x := hp.sqrt hpos.ne'
  have ha : HasDerivAt (bulkA p f) (p x*bulkB p p' f f' x) x := by
    have H := hs.mul hf
    have E : p' x/(2*c)*f x+c*f' x = p x*bulkB p p' f f' x := by
      unfold bulkB
      change _ = p x*((f' x+(p' x/(2*p x))*f x)/c)
      rw [← hc2]
      field_simp [hc.ne']
      ring
    exact E ▸ H
  have hdiv : HasDerivAt (fun y => p' y/(2*p y))
      ((p'' x*(2*p x)-p' x*(2*p' x))/(2*p x)^2) x :=
    hpp.div (hp.const_mul 2) (mul_ne_zero (by norm_num) hpos.ne')
  have hb : HasDerivAt (bulkB p p' f f')
      ((-p x+bulkE p p' p'' x)*bulkA p f x) x := by
    have H := (hff.add (hdiv.mul hf)).div hs hc.ne'
    change HasDerivAt (bulkB p p' f f')
      (((-(p x)^2*f x+(((p'' x*(2*p x)-p' x*(2*p' x))/(2*p x)^2)*f x+
        (p' x/(2*p x))*f' x))*c -
        (f' x+(p' x/(2*p x))*f x)*(p' x/(2*c)))/c^2) x at H
    have E : ((-(p x)^2*f x+(((p'' x*(2*p x)-p' x*(2*p' x))/(2*p x)^2)*f x+
        (p' x/(2*p x))*f' x))*c -
        (f' x+(p' x/(2*p x))*f x)*(p' x/(2*c)))/c^2 =
        (-p x+bulkE p p' p'' x)*bulkA p f x := by
      unfold bulkA bulkE
      change _ = (-p x+(p'' x/(2*p x^2)-3*(p' x)^2/(4*p x^3)))*(c*f x)
      rw [← hc2]
      field_simp [hc.ne']
      ring
    exact E ▸ H
  have H := (ha.ofReal_comp).add (hb.ofReal_comp.const_mul I)
  have E : ((p x*bulkB p p' f f' x:ℝ):ℂ) + I*(((-p x+bulkE p p' p'' x)*bulkA p f x:ℝ):ℂ) =
      -I*(p x:ℂ)*w x+I*(bulkE p p' p'' x:ℂ)*(w x).re := by
    unfold w
    simp only [add_re, ofReal_re, mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_zero,add_zero]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  exact E ▸ H
open QuantumLTF.Membership.Supplement Aux_w_53_hermite

private noncomputable def bulkSeed (k : ℕ) : ℂ :=
  let lam := (k:ℝ)+1/2
  (bulkA (bulkP lam) (section5_hermite_wave k) 0 : ℂ)+
    I*(bulkB (bulkP lam) (bulkP₁ lam) (section5_hermite_wave k) (deriv (section5_hermite_wave k)) 0 : ℂ)

theorem oscillator_bulk_sample_error (k : ℕ) (hk : 200 ≤ k) (x : ℝ)
    (hx : |x| ≤ (9/5)*Real.sqrt ((k:ℝ)+1/2)) :
    let lam := (k:ℝ)+1/2
    let phase := bulkAngle lam x
    |Real.sqrt (bulkP lam x)*section5_hermite_wave k x -
      (Complex.exp (-(phase:ℂ)*I)*bulkSeed k).re| ≤ 144/lam*‖bulkSeed k‖ := by
  intro lam θ
  let ψ := section5_hermite_wave k
  let p := bulkP lam
  let p₁ := bulkP₁ lam
  let p₂ := bulkP₂ lam
  let L := (9/5)*Real.sqrt lam
  let ε := 40/(Real.sqrt lam)^3
  let w (y : ℝ) : ℂ := (bulkA p ψ y:ℂ)+I*(bulkB p p₁ ψ (deriv ψ) y:ℂ)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsmall : ε*L ≤ 1/2 := by
    have H : ε*L = 72/lam := by
      dsimp [ε,L]
      have h := (Real.sqrt_pos.mpr hlam).ne'
      field_simp [h,hlam.ne']
      rw [Real.sq_sqrt hlam.le]
      ring
    rw [H,div_le_iff₀ hlam]
    have K : (200:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [lam]
    linarith
  have hpar (y : ℝ) (hy : y ∈ Icc (-L) L) := oscillator_bulk_parameters lam y hlam (abs_le.mpr hy)
  have H (y : ℝ) (hy : y ∈ Icc (-L) L) :
      HasDerivAt w (-I*(p y:ℂ)*w y+I*(bulkE p p₁ p₂ y:ℂ)*(w y).re) y := by
    have H₀ := hpar y hy
    have hp : 0 < p y := (show 0 < (2/5)*Real.sqrt lam by positivity).trans_le H₀.1
    have hz : p y^2 = lam-y^2/4 := by
      have hh : 0 ≤ lam-y^2/4 := by
        have E : lam-y^2/4 > 0 := by
          have HH := mul_self_le_mul_self (abs_nonneg y) (abs_le.mpr hy)
          rw [← pow_two,← pow_two,sq_abs] at HH
          dsimp [L] at HH
          rw [mul_pow,Real.sq_sqrt hlam.le] at HH
          nlinarith
        exact E.le
      exact Real.sq_sqrt hh
    have HF : HasDerivAt ψ (deriv ψ y) y :=
      (qht_wave_hasDerivAt k y).differentiableAt.hasDerivAt
    have HFF : HasDerivAt (deriv ψ) (-(p y)^2*ψ y) y := by
      rw [hz,neg_sub]
      exact qht_hermite_bulk_ode k y
    exact oscillator_wkb_system p p₁ p₂ ψ (deriv ψ) hp H₀.2.1 H₀.2.2.1 HF HFF
  have HT := qht_hermite_rotating_frame_bound (bulkAngle lam) p (bulkE p p₁ p₂) w
    hL hε hsmall (by simp [bulkAngle]) (fun y hy => (hpar y hy).2.2.2.1)
    (fun y hy => (hpar y hy).2.2.2.2) H x (abs_le.mp hx)
  have HE : 2*ε*L = 144/lam := by
    dsimp [ε,L]
    have hn := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hn,hlam.ne']
    rw [Real.sq_sqrt hlam.le]
    ring
  rw [HE] at HT
  have HR := (Complex.abs_re_le_norm (w x-Complex.exp (-(θ:ℂ)*I)*w 0)).trans HT
  have hw0 : w 0 = bulkSeed k := rfl
  have hwx : (w x).re = Real.sqrt (bulkP lam x)*section5_hermite_wave k x := by
    simp [w,bulkA,p,ψ,Complex.mul_re]
  rwa [Complex.sub_re,hw0,hwx] at HR

open Aux_w_53_hermite QuantumLTF.Membership.Supplement Polynomial
open scoped Nat
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem hermite_zero_coeff (k : ℕ) :
    section5_hermite_wave k 0 =
      (Real.sqrt (phi 0)/Real.sqrt (k.factorial:ℝ)) * ((Polynomial.hermite k).coeff 0 : ℝ) := by
  unfold section5_hermite_wave h1D Hpoly
  rw [← Polynomial.coeff_zero_eq_aeval_zero',div_eq_mul_inv]
  simp
  ring

private theorem wave_even_seed (m : ℕ) :
    section5_hermite_wave (2*m) 0 =
      (-1:ℝ)^m*((Real.sqrt (phi 0)/Real.sqrt ((2*m).factorial:ℝ))*((2*m-1)‼ : ℝ)) := by
  rw [hermite_zero_coeff]
  have H := Polynomial.coeff_hermite_explicit m 0
  simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,mul_one] at H
  rw [H]
  push_cast
  ring

private theorem wave_odd_zero (m : ℕ) : section5_hermite_wave (2*m+1) 0 = 0 := by
  rw [hermite_zero_coeff,Polynomial.coeff_hermite_of_odd_add]
  · simp
  · exact ⟨m,by omega⟩

private theorem wave_slope_zero (k : ℕ) :
    deriv (section5_hermite_wave k) 0 =
      Real.sqrt (k:ℝ)*section5_hermite_wave (k-1) 0 := by
  have H := (qht_wave_hasDerivAt k 0).deriv
  have E := x_mul_h1D_eq k (0:ℝ)
  simp only [zero_mul] at E
  have F : (if k = 0 then 0 else Real.sqrt (k:ℝ)*h1D (k-1) 0) =
      Real.sqrt (k:ℝ)*h1D (k-1) 0 := by by_cases hk : k = 0 <;> simp [hk]
  rw [F] at E
  rw [H]
  unfold section5_hermite_wave
  linear_combination (Real.sqrt (phi 0)/2)*E

private theorem doublefactorial_even_split (m : ℕ) :
    ((2*m).factorial : ℝ) = (2:ℝ)^m*(m.factorial:ℝ)*((2*m-1)‼ : ℝ) := by
  cases m with
  | zero => norm_num [Nat.doubleFactorial]
  | succ m =>
    have H := Nat.factorial_eq_mul_doubleFactorial (2*(m+1)-1)
    rw [show 2*(m+1)-1+1 = 2*(m+1) by omega,Nat.doubleFactorial_two_mul] at H
    exact_mod_cast H

theorem oscillator_seed_even_square (m : ℕ) :
    (section5_hermite_wave (2*m) 0)^2 =
      phi 0 * ((2*m).factorial:ℝ)/(4^m*(m.factorial:ℝ)^2) := by
  have hφ := (phi_pos 0).le
  have hm : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hM : 0 < ((2*m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*m)
  have hpow : ((2:ℝ)^m)^2 = (4:ℝ)^m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have D := doublefactorial_even_split m
  have hneg : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [wave_even_seed,mul_pow,hneg,one_mul,mul_pow,div_pow,Real.sq_sqrt hφ,Real.sq_sqrt hM.le,← hpow]
  field_simp [hm.ne',hM.ne']
  nlinarith [congrArg (fun x : ℝ => phi 0*x^2) D]

theorem oscillator_seed_even_sign (m : ℕ) :
    0 < (-1:ℝ)^m*section5_hermite_wave (2*m) 0 := by
  rw [wave_even_seed,← mul_assoc,← pow_two,← pow_mul,mul_comm m 2,pow_mul]
  have ha : 0 < ((2*m-1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2*m-1)
  have hb : 0 < Real.sqrt ((2*m).factorial:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (2*m))
  norm_num
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (phi_pos 0)) hb) ha

theorem oscillator_seed_odd (m : ℕ) :
    section5_hermite_wave (2*m+1) 0 = 0 ∧
    deriv (section5_hermite_wave (2*m+1)) 0 =
      Real.sqrt ((2*m+1:ℕ):ℝ)*section5_hermite_wave (2*m) 0 := by
  exact ⟨wave_odd_zero m,by rw [wave_slope_zero]; rfl⟩

theorem oscillator_seed_even_slope (m : ℕ) : deriv (section5_hermite_wave (2*m)) 0 = 0 := by
  rw [wave_slope_zero]
  cases m with
  | zero => simp
  | succ m =>
    rw [show 2*(m+1)-1 = 2*m+1 by omega,wave_odd_zero,mul_zero]
set_option autoImplicit false
set_option maxHeartbeats 850000

private noncomputable def a (m : ℕ) : ℝ :=
  ((2*m).factorial:ℝ)/(4^m*(m.factorial:ℝ)^2)

private theorem a_pos (m : ℕ) : 0 < a m := by
  unfold a
  exact div_pos (by exact_mod_cast Nat.factorial_pos (2*m))
    (mul_pos (by positivity) (pow_pos (by exact_mod_cast Nat.factorial_pos m) _))

private theorem a_succ (m : ℕ) : a (m+1) = a m*(2*(m:ℝ)+1)/(2*(m:ℝ)+2) := by
  unfold a
  rw [show 2*(m+1) = ((2*m)+1)+1 by omega,Nat.factorial_succ (2*m+1),Nat.factorial_succ (2*m),
    Nat.factorial_succ m,pow_succ (4:ℝ) m]
  push_cast
  have H : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have Hm : 0 < (m:ℝ)+1 := by positivity
  have Hm' : 0 < 2*(m:ℝ)+2 := by positivity
  have : (4:ℝ)^m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [this,H,Hm.ne',Hm'.ne']
  ring

theorem oscillator_central_binomial_bounds (m : ℕ) :
    1/(2*Real.sqrt ((m:ℝ)+1)) ≤ a m ∧ a m ≤ 1/Real.sqrt ((m:ℝ)+1) := by
  have hn : ∀ m : ℕ, (a m)^2*((m:ℝ)+1) ≤ 1 := by
    intro m
    induction m with
    | zero => norm_num [a]
    | succ m ih =>
      rw [a_succ]
      push_cast
      have hm : 0 ≤ (m:ℝ) := by positivity
      have he : (2*(m:ℝ)+1)^2*((m:ℝ)+1+1) ≤ (2*(m:ℝ)+2)^2*((m:ℝ)+1) := by nlinarith
      rw [div_pow,mul_pow,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left he (sq_nonneg (a m))
      have h' := mul_le_mul_of_nonneg_left ih (show 0 ≤ (2*(m:ℝ)+2)^2 by positivity)
      nlinarith
  have hm : ∀ m : ℕ, m ≥ 1 → 1/4 ≤ (a m)^2*(m:ℝ) := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro _
      by_cases h : m = 0
      · subst m
        norm_num [a,Nat.factorial]
      · have hk : 1 ≤ m := by omega
        have ih := ih hk
        rw [a_succ]
        push_cast
        have he : (2*(m:ℝ)+2)^2*(m:ℝ) ≤ (2*(m:ℝ)+1)^2*((m:ℝ)+1) := by nlinarith
        rw [div_pow,mul_pow,div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity)).mpr
        have h := mul_le_mul_of_nonneg_left he (sq_nonneg (a m))
        have h' := mul_le_mul_of_nonneg_right ih (show 0 ≤ (2*(m:ℝ)+2)^2 by positivity)
        nlinarith
  have hpos : 0 < (m:ℝ)+1 := by positivity
  have hI : 1/4 ≤ (a m)^2*((m:ℝ)+1) := by
    by_cases h : m = 0
    · subst m
      norm_num [a]
    · have h' : (a m)^2*(m:ℝ) ≤ (a m)^2*((m:ℝ)+1) := by gcongr; linarith
      exact (hm m (by omega)).trans h'
  constructor
  · apply (sq_le_sq₀ (by positivity) (a_pos m).le).mp
    rw [div_pow,one_pow,mul_pow,Real.sq_sqrt hpos.le]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  · apply (sq_le_sq₀ (a_pos m).le (by positivity)).mp
    rw [div_pow,one_pow,Real.sq_sqrt hpos.le]
    apply (le_div_iff₀ hpos).mpr
    exact hn m
private noncomputable def bulkPolar (k : ℕ) : ℂ :=
  ((-1:ℝ)^(k/2):ℂ) * (if k%2=0 then 1 else I)

private theorem bulkPolar_norm (k : ℕ) : ‖bulkPolar k‖ = 1 := by
  unfold bulkPolar
  simp only [norm_mul,norm_pow,Complex.ofReal_neg,Complex.ofReal_one,norm_neg,norm_one,one_pow,one_mul]
  split_ifs <;> simp

private theorem seed_scaling_even (m : ℕ) :
    bulkSeed (2*m) =
      (Real.sqrt (bulkP ((2*m:ℕ)+1/2) 0) * section5_hermite_wave (2*m) 0:ℝ) := by
  unfold bulkSeed bulkA bulkB bulkP₁
  rw [oscillator_seed_even_slope]
  simp

private theorem seed_scaling_odd (m : ℕ) :
    bulkSeed (2*m+1) =
      I*((Real.sqrt ((2*m+1:ℕ):ℝ)*section5_hermite_wave (2*m) 0/
        Real.sqrt (bulkP ((2*m+1:ℕ)+1/2) 0) : ℝ):ℂ) := by
  obtain ⟨h₀,h₁⟩ := oscillator_seed_odd m
  unfold bulkSeed bulkA bulkB
  simp [h₀,h₁]

private theorem bulk_seed_polar (k : ℕ) :
    0 < ‖bulkSeed k‖ ∧ bulkSeed k = (‖bulkSeed k‖:ℂ)*bulkPolar k := by
  have P (n : ℕ) : 0 < Real.sqrt (bulkP ((n:ℝ)+1/2) 0) := by
    unfold bulkP
    simp only [zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
    positivity
  have E (m : ℕ) (u : ℝ) (hu : 0 < (-1:ℝ)^m*u) :
      0 < |u| ∧ u = |u| * (-1:ℝ)^m := by
    have H : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul,mul_comm m 2,pow_mul]; norm_num
    have hu' : u ≠ 0 := by intro H; simp [H] at hu
    refine ⟨abs_pos.mpr hu',?_⟩
    have A : |u| = (-1:ℝ)^m*u := by
      have hh := abs_of_pos hu
      rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
    rw [A]
    nlinarith only [congrArg (fun z : ℝ => z*u) H]
  have hk : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  obtain ⟨m,hm⟩ : ∃ m : ℕ, k = 2*m ∨ k=2*m+1 := ⟨k/2,hk⟩
  rcases hm with he | ho
  · subst k
    rw [seed_scaling_even]
    let u := Real.sqrt (bulkP ((2*m:ℕ)+1/2) 0)*section5_hermite_wave (2*m) 0
    have hu : 0 < (-1:ℝ)^m*u := by
      unfold u
      rw [mul_left_comm]
      exact mul_pos (P (2*m)) (oscillator_seed_even_sign m)
    have h := E m u hu
    change 0 < ‖(u:ℂ)‖ ∧ (u:ℂ) = (‖(u:ℂ)‖:ℂ)*bulkPolar (2*m)
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine ⟨h.1,?_⟩
    have H₁ : (2*m)/2 = m := by omega
    have H₂ : (2*m)%2 = 0 := by omega
    unfold bulkPolar
    rw [H₁,if_pos H₂,mul_one]
    exact_mod_cast h.2
  · subst k
    rw [seed_scaling_odd]
    let u := Real.sqrt ((2*m+1:ℕ):ℝ)*section5_hermite_wave (2*m) 0/
      Real.sqrt (bulkP ((2*m+1:ℕ)+1/2) 0)
    have hu : 0 < (-1:ℝ)^m*u := by
      unfold u
      rw [← mul_div_assoc,mul_left_comm]
      exact div_pos (mul_pos (by positivity) (oscillator_seed_even_sign m)) (P (2*m+1))
    have h := E m u hu
    change 0 < ‖I*(u:ℂ)‖ ∧ I*(u:ℂ) = (‖I*(u:ℂ)‖:ℂ)*bulkPolar (2*m+1)
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine ⟨h.1,?_⟩
    have H₁ : (2*m+1)/2 = m := by omega
    have H₂ : (2*m+1)%2 ≠ 0 := by omega
    unfold bulkPolar
    rw [H₁,if_neg H₂,← mul_assoc,mul_comm I]
    exact congrArg (fun z : ℂ => z*I) (by exact_mod_cast h.2)

private theorem bulk_seed_upper (k : ℕ) : ‖bulkSeed k‖ ≤ Real.sqrt (Real.sqrt 2*phi 0) := by
  have hφ := (phi_pos 0).le
  have hφ₀ : 0 ≤ Real.sqrt 2*phi 0 := by positivity
  have hk : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  obtain ⟨m,hm⟩ : ∃ m : ℕ, k = 2*m ∨ k=2*m+1 := ⟨k/2,hk⟩
  have HB := (oscillator_central_binomial_bounds m).2
  have hp0 (r : ℝ) : bulkP r 0 = Real.sqrt r := by simp [bulkP]
  have hpos : 0 < Real.sqrt ((m:ℝ)+1) := by positivity
  have Hsq : Real.sqrt (2*((m:ℝ)+1)) = Real.sqrt 2*Real.sqrt ((m:ℝ)+1) :=
    Real.sqrt_mul (by norm_num) _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hφ₀]
  rcases hm with he | ho
  · subst k
    rw [seed_scaling_even,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt,oscillator_seed_even_square,hp0]
    · have hLam : Real.sqrt ((2*m:ℕ)+1/2) ≤ Real.sqrt 2*Real.sqrt ((m:ℝ)+1) := by
        rw [← Hsq]
        apply Real.sqrt_le_sqrt
        push_cast
        linarith
      have H : Real.sqrt ((2*m:ℕ)+1/2)*(phi 0*a m) ≤ Real.sqrt 2*phi 0 := by
        calc
          _ ≤ (Real.sqrt 2*Real.sqrt ((m:ℝ)+1))*(phi 0*(1/Real.sqrt ((m:ℝ)+1))) := by
            refine mul_le_mul hLam (mul_le_mul_of_nonneg_left HB hφ) ?_ (by positivity)
            unfold a
            positivity
          _ = _ := by field_simp [hpos.ne'] <;> ring
      have E : phi 0 * a m = phi 0 * ((2*m).factorial:ℝ)/(4^m*(m.factorial:ℝ)^2) := by unfold a; ring
      rw [E] at H
      exact H
    · rw [hp0]
      positivity
  · subst k
    rw [seed_scaling_odd,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      div_pow,mul_pow,Real.sq_sqrt,Real.sq_sqrt,oscillator_seed_even_square,hp0]
    · let n := ((2*m+1:ℕ):ℝ)
      have hLam : Real.sqrt (n+1/2) ≤ Real.sqrt 2*Real.sqrt ((m:ℝ)+1) := by
        rw [← Hsq]
        apply Real.sqrt_le_sqrt
        dsimp [n]
        push_cast
        linarith
      have h₀ : 0 < Real.sqrt (n+1/2) := by dsimp [n]; positivity
      have hN : n/Real.sqrt (n+1/2) ≤ Real.sqrt (n+1/2) := by
        rw [div_le_iff₀ h₀,← pow_two,Real.sq_sqrt (by dsimp [n]; positivity)]
        linarith
      have H : (n/Real.sqrt (n+1/2)) * (phi 0 * a m) ≤ Real.sqrt 2*phi 0 := by
        calc
          _ ≤ (Real.sqrt 2*Real.sqrt ((m:ℝ)+1)) * (phi 0 * (1/Real.sqrt ((m:ℝ)+1))) := by
            refine mul_le_mul (hN.trans hLam) (mul_le_mul_of_nonneg_left HB hφ) ?_ (by positivity)
            unfold a
            positivity
          _ = _ := by field_simp [hpos.ne'] <;> ring
      have E : n*(phi 0*((2*m).factorial:ℝ)/(4^m*(m.factorial:ℝ)^2))/Real.sqrt (n+1/2) =
          (n/Real.sqrt (n+1/2))*(phi 0*a m) := by unfold a; ring
      exact E.symm ▸ H
    · rw [hp0]; positivity
    · positivity
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

private noncomputable def posPow (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x^n else 0

private theorem posPow_zero (n : ℕ) (hn : n ≠ 0) : posPow n 0 = 0 := by
  simp [posPow,zero_pow hn]

private theorem posPow_hasDeriv (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (posPow n) ((n:ℝ)*posPow (n-1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have H : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x := hasDerivAt_const _ _
    have E : posPow n =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds hx).mono fun y hy => if_neg (not_le_of_gt hy)
    simpa [posPow,if_neg (not_le_of_gt hx)] using H.congr_of_eventuallyEq E
  · have h₀ : n ≠ 0 := by omega
    have h₁ : n-1 ≠ 0 := by omega
    have A : HasDerivWithinAt (posPow n) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro t ht
        rcases lt_or_eq_of_le (show t ≤ 0 from ht) with ht | rfl
        · exact if_neg (not_le_of_gt ht)
        · exact posPow_zero n h₀
      · exact posPow_zero n h₀
    have B : HasDerivWithinAt (posPow n) 0 (Ici 0) 0 := by
      have H : HasDerivAt (fun t : ℝ => t^n) 0 0 := by
        have Z := (hasDerivAt_id (0:ℝ)).pow n
        change HasDerivAt ((id : ℝ → ℝ)^n) 0 0
        simpa [zero_pow h₁] using Z
      apply H.hasDerivWithinAt.congr
      · intro t ht
        exact if_pos ht
      · exact if_pos le_rfl
    have C := A.union B
    rw [Iic_union_Ici,hasDerivWithinAt_univ] at C
    simpa [posPow_zero _ h₁] using C
  · have H : HasDerivAt (fun t : ℝ => t^n) ((n:ℝ)*x^(n-1)) x := by
      change HasDerivAt ((id : ℝ → ℝ)^n) _ _
      simpa using (hasDerivAt_id x).pow n
    have E : posPow n =ᶠ[𝓝 x] fun y => y^n :=
      (lt_mem_nhds hx).mono fun y hy => if_pos hy.le
    simpa [posPow,if_pos hx.le] using H.congr_of_eventuallyEq E

private noncomputable def ramp (x : ℝ) : ℝ :=
  10*posPow 3 x-15*posPow 4 x+6*posPow 5 x
    - (10*posPow 3 (x-1)+15*posPow 4 (x-1)+6*posPow 5 (x-1))

private noncomputable def ramp₁ (x : ℝ) : ℝ :=
  30*posPow 2 x-60*posPow 3 x+30*posPow 4 x
    - (30*posPow 2 (x-1)+60*posPow 3 (x-1)+30*posPow 4 (x-1))

private noncomputable def ramp₂ (x : ℝ) : ℝ :=
  60*posPow 1 x-180*posPow 2 x+120*posPow 3 x
    - (60*posPow 1 (x-1)+180*posPow 2 (x-1)+120*posPow 3 (x-1))

private theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (ramp₁ x) x := by
  have H (n : ℕ) (hn : 2 ≤ n) :=
    (posPow_hasDeriv n hn (x-1)).comp x ((hasDerivAt_id x).sub_const 1)
  have f := (((posPow_hasDeriv 3 (by decide) x).const_mul 10).sub
      ((posPow_hasDeriv 4 (by decide) x).const_mul 15)).add
        ((posPow_hasDeriv 5 (by decide) x).const_mul 6)
  have g := ((((H 3 (by decide)).const_mul 10).add ((H 4 (by decide)).const_mul 15)).add
        ((H 5 (by decide)).const_mul 6))
  have A := f.sub g
  convert A using 1 <;> try rfl
  · norm_num [ramp₁]
    ring

private theorem ramp_deriv₂ (x : ℝ) : HasDerivAt ramp₁ (ramp₂ x) x := by
  have H (n : ℕ) (hn : 2 ≤ n) :=
    (posPow_hasDeriv n hn (x-1)).comp x ((hasDerivAt_id x).sub_const 1)
  have f := (((posPow_hasDeriv 2 (by decide) x).const_mul 30).sub
      ((posPow_hasDeriv 3 (by decide) x).const_mul 60)).add
        ((posPow_hasDeriv 4 (by decide) x).const_mul 30)
  have g := ((((H 2 (by decide)).const_mul 30).add ((H 3 (by decide)).const_mul 60)).add
        ((H 4 (by decide)).const_mul 30))
  have A := f.sub g
  convert A using 1 <;> try rfl
  · norm_num [ramp₂]
    ring

private theorem ramp_left (x : ℝ) (hx : x ≤ 0) : ramp x = 0 := by
  rcases lt_or_eq_of_le hx with h | rfl
  · simp [ramp,posPow,if_neg (not_le_of_gt h),if_neg (show ¬0 ≤ x-1 by linarith),if_neg (show ¬1 ≤ x by linarith)]
  · norm_num [ramp,posPow]

private theorem ramp_right (x : ℝ) (hx : 1 ≤ x) : ramp x = 1 := by
  simp only [ramp,posPow,if_pos (show 0 ≤ x by linarith),if_pos (show 0 ≤ x-1 by linarith)]
  ring

private theorem ramp_unit (x : ℝ) : ramp x ∈ Icc 0 1 := by
  by_cases hx : x ≤ 0
  · rw [ramp_left _ hx]
    exact ⟨le_rfl,by norm_num⟩
  by_cases h₁ : 1 ≤ x
  · rw [ramp_right _ h₁]
    exact ⟨by norm_num,le_rfl⟩
  have hx' : 0 ≤ x := by linarith
  have hx₁ : 0 ≤ 1-x := by linarith
  have E : ramp x = x^3*(1+3*(1-x)+6*(1-x)^2) := by
    simp only [ramp,posPow,if_pos hx',if_neg (show ¬ 0 ≤ x-1 by linarith)]
    ring
  have F : 1-ramp x = (1-x)^3*(1+3*x+6*x^2) := by rw [E]; ring
  exact ⟨E ▸ (by positivity), sub_nonneg.mp (F ▸ (by positivity))⟩

private theorem ramp_contDiff : ContDiff ℝ 2 ramp := by
  have H (n : ℕ) (hn : 1 ≤ n) : Continuous (posPow n) := by
    have E : posPow n = fun x => (max x 0)^n := by
      funext x
      by_cases hx : 0 ≤ x
      · rw [max_eq_left hx,posPow,if_pos hx]
      · rw [max_eq_right (le_of_not_ge hx),posPow,if_neg hx,zero_pow (by omega)]
    rw [E]
    fun_prop
  have c₂ : Continuous ramp₂ := by
    unfold ramp₂
    have h₁ := H 1 (by decide)
    have h₂ := H 2 (by decide)
    have h₃ := H 3 (by decide)
    fun_prop
  change ContDiff ℝ ((1:WithTop ℕ∞)+1) ramp
  apply (contDiff_succ_iff_deriv).2
  refine ⟨fun x => (ramp_deriv x).differentiableAt,by norm_num,?_⟩
  rw [funext fun x => (ramp_deriv x).deriv]
  change ContDiff ℝ ((0:WithTop ℕ∞)+1) ramp₁
  apply (contDiff_succ_iff_deriv).2
  refine ⟨fun x => (ramp_deriv₂ x).differentiableAt,by norm_num,?_⟩
  rw [funext fun x => (ramp_deriv₂ x).deriv]
  exact contDiff_zero.mpr c₂

private noncomputable def cutoff (r s x : ℝ) : ℝ :=
  1-ramp ((x^2-r^2)/(s^2-r^2))

theorem oscillator_cutoff (r s : ℝ) (hr : 0 ≤ r) (hs : r < s) :
    ContDiff ℝ 2 (cutoff r s) ∧ HasCompactSupport (cutoff r s) ∧
      (∀ x, cutoff r s x ∈ Icc 0 1) ∧ (∀ x, |x| ≤ r → cutoff r s x = 1) ∧
      (∀ x, s ≤ |x| → cutoff r s x = 0) := by
  have hD : 0 < s^2-r^2 := by nlinarith
  have hd : ContDiff ℝ 2 (fun x : ℝ => (x^2-r^2)/(s^2-r^2)) := by fun_prop
  have hC : ContDiff ℝ 2 (cutoff r s) := contDiff_const.sub (ramp_contDiff.comp hd)
  have h₁ (x : ℝ) (hx : |x| ≤ r) : cutoff r s x = 1 := by
    unfold cutoff
    rw [ramp_left,sub_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ hD.le
    nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2, sq_abs x]
  have h₀ (x : ℝ) (hx : s ≤ |x|) : cutoff r s x = 0 := by
    unfold cutoff
    rw [ramp_right,sub_self]
    apply (le_div_iff₀ hD).mpr
    nlinarith [pow_le_pow_left₀ (hr.trans hs.le) hx 2,sq_abs x]
  refine ⟨hC,?_,?_,h₁,h₀⟩
  · apply HasCompactSupport.intro (K := Icc (-s) s) isCompact_Icc
    intro x hx
    apply h₀
    exact le_of_not_ge (fun hh => hx (abs_le.mp hh))
  · intro x
    obtain ⟨h₀,h₁⟩ := ramp_unit ((x^2-r^2)/(s^2-r^2))
    exact ⟨by unfold cutoff; linarith,by unfold cutoff; linarith⟩

open MeasureTheory Set QuantumLTF.Membership.Supplement Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem oscillator_mass_away_turning_point (k : ℕ) :
    let r := (8/5)*Real.sqrt ((k:ℝ)+1/2)
    7/32 ≤ ∫ x in Icc (-r) r, (section5_hermite_wave k x)^2 := by
  intro r
  let f := section5_hermite_wave k
  let s := Icc (-r) r
  have hr : 0 < r := by dsimp [r]; positivity
  have H (x : ℝ) (hx : x ∈ sᶜ) : r ≤ |x| := by
    exact le_of_not_ge (fun hh => hx (abs_le.mp hh))
  have hs : MeasurableSet s := measurableSet_Icc
  have hi : Integrable (fun x => (f x)^2) := by
    simpa [f,pow_two] using (section5_hermite_wave_integrable_product k k)
  have he : (∫ x, (f x)^2) = 1 := by
    simpa [f,pow_two] using
      (section5_wave_sum_product_integral (ι := Unit) (κ := Unit)
        (fun _ => 1) (fun _ => 1) (fun _ => k) (fun _ => k))
  have hd : Integrable (fun x => x^2*(f x)^2) := by
    have H := qht_hermite_position_moment k
    by_contra hn
    rw [integral_undef hn] at H
    have : 0 ≤ (k:ℝ) := by positivity
    linarith
  have hB : (∫ x in sᶜ, (f x)^2) ≤ (∫ x, x^2*(f x)^2)/r^2 := by
    rw [← integral_div]
    refine (setIntegral_mono_on hi.integrableOn (hd.div_const (r^2)).integrableOn hs.compl ?_).trans ?_
    · intro x hx
      apply (le_div_iff₀ (by positivity)).mpr
      have hh := pow_le_pow_left₀ hr.le (H x hx) 2
      rw [sq_abs] at hh
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hh (sq_nonneg (f x))
    · exact setIntegral_le_integral (hd.div_const _) (ae_of_all _ fun _ => by positivity)
  have HP : (∫ x, x^2*(f x)^2) = 2*(k:ℝ)+1 := qht_hermite_position_moment k
  rw [HP] at hB
  have hr₂ : r^2 = (64/25)*((k:ℝ)+1/2) := by
    unfold r
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have Hconst : (2*(k:ℝ)+1)/r^2 = 25/32 := by
    rw [hr₂]
    field_simp [show (k:ℝ)+1/2 ≠ 0 by positivity] <;> ring
  have Hsplit := integral_add_compl hs hi
  rw [Hconst] at hB
  rw [he] at Hsplit
  change 7/32 ≤ ∫ x in s, (f x)^2
  linarith

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership.Supplement
open MeasureTheory Aux_w_53_hermite
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def oscillator_sample (q : ℕ) (g : ℝ → ℝ) : EuclideanSpace ℂ (Qubits q) :=
  WithLp.toLp 2 fun z => ((Real.sqrt (gridSpacing (2^q))*g (scalarGrid z) : ℝ) : ℂ)

theorem oscillator_sample_upper (q : ℕ) (g df ddf : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt (fun y => (g y)^2) (df x) x)
    (hd : ∀ x, HasDerivAt df (ddf x) x)
    (hdd : Continuous ddf)
    (hi : Integrable (fun x => |ddf x|))
    (hfi : Integrable (fun x => (g x)^2)) :
    ‖oscillator_sample q g‖^2 ≤ (∫ x, (g x)^2) +
      (4*Real.pi/(2:ℝ)^q)*(∫ x, |ddf x|) := by
  let M : ℕ := 2^q
  let h : ℝ := gridSpacing M
  let a : ℝ := -(↑(2^(q-1) : ℕ):ℝ)*h-h/2
  let f (x : ℝ) := (g x)^2
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hx (z : Qubits q) :
      scalarGrid z = a+((bitsEquivFin q z : ℕ):ℝ)*h+h/2 := by
    rw [bitsEquivFin_apply]
    have hz : bitsToNat z = bitsValue z := rfl
    rw [hz]
    unfold scalarGrid a h gridSpacing M
    push_cast
    ring
  have hm (z : Qubits q) : ‖oscillator_sample q g z‖^2 = h*f (scalarGrid z) := by
    change ‖((Real.sqrt h*g (scalarGrid z) : ℝ) : ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hh]
  have hsum : ‖oscillator_sample q g‖^2 = h*(∑ j ∈ Finset.range M, f (a+(j:ℝ)*h+h/2)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hm,hx]
    change (∑ z : Qubits q, h*f (a+((bitsEquivFin q z : ℕ):ℝ)*h+h/2)) = _
    rw [Equiv.sum_comp (bitsEquivFin q) (fun j : Fin M => h*f (a+((j:ℕ):ℝ)*h+h/2))]
    rw [Finset.mul_sum]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => h*f (a+(j:ℝ)*h+h/2)) M
  have ha : a ≤ a+(M:ℝ)*h := le_add_of_nonneg_right (by positivity)
  have hwhole (g : ℝ → ℝ) (hg : Integrable g) (hn : ∀ x, 0 ≤ g x) :
      (∫ x in a..a+(M:ℝ)*h, g x) ≤ ∫ x, g x := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_le_integral hg (ae_of_all _ hn)
  have hff := hwhole f hfi (fun x => sq_nonneg _)
  have hsecond := hwhole (fun x => |ddf x|) hi (fun x => abs_nonneg _)
  have hm := midpoint_chain_second_derivative f df ddf hf hd hdd a h hh M
  have hc : ‖oscillator_sample q g‖^2 ≤ (∫ x, f x) + h^2*(∫ x, |ddf x|) := by
    rw [hsum]
    have hb := (le_abs_self _).trans (hm.trans (mul_le_mul_of_nonneg_left hsecond (sq_nonneg h)))
    linarith
  apply hc.trans_eq
  have hsq : h^2 = 4*Real.pi/(2:ℝ)^q := by
    unfold h gridSpacing M
    rw [Real.sq_sqrt (by positivity)]
    norm_cast
  rw [hsq]

private theorem prob_hermite_eq (k : ℕ) (x : ℝ) : hermiteFn k x = h1D k x := by
  simp [hermiteFn,h1D,Hpoly,Polynomial.aeval_def,Polynomial.eval_map,div_eq_mul_inv,mul_comm]

theorem oscillator_sample_wave (q k : ℕ) :
    oscillator_sample q (section5_hermite_wave k) = discreteHermiteKet q k := by
  let M : ℝ := (2:ℝ)^q
  have hm : 0 < M := by dsimp [M]; positivity
  ext i
  let x := scalarGrid i
  have hnorm : ((2/M)^(1/4:ℝ))^2 = Real.sqrt (2/M) := by
    rw [pow_two,← Real.rpow_add (by positivity : 0 < 2/M),Real.sqrt_eq_rpow]
    norm_num
  have hcoeff : Real.sqrt (2/M) = gridSpacing (2^q)*(Real.sqrt (2*Real.pi))⁻¹ := by
    unfold gridSpacing
    push_cast
    change Real.sqrt (2/M) = Real.sqrt (4*Real.pi/M)*(Real.sqrt (2*Real.pi))⁻¹
    rw [← div_eq_mul_inv,← Real.sqrt_div (by positivity : 0 ≤ 4*Real.pi/M)]
    congr 1
    field_simp
    ring
  have hexp : (Real.exp (-x^2/4))^2 = Real.exp (-(x^2/2)) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hng : 0 ≤ gridSpacing (2^q) := Real.sqrt_nonneg _
  have E : Real.sqrt (gridSpacing (2^q))*Real.sqrt (phi x) =
      (2/M)^(1/4:ℝ)*Real.exp (-x^2/4) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hng,Real.sq_sqrt (phi_pos x).le,hnorm,hexp,hcoeff,phi_def]
    ring
  change ((Real.sqrt (gridSpacing (2^q))*section5_hermite_wave k x : ℝ) : ℂ) =
    (((2/M)^(1/4:ℝ)*Real.exp (-x^2/4)*hermiteFn k x : ℝ) : ℂ)
  rw [prob_hermite_eq,section5_hermite_wave,← mul_assoc,E]

theorem oscillator_sample_residual (q L : ℕ) (g : ℝ → ℝ) (α : Fin L → ℝ) :
    oscillator_sample q (fun x => g x-∑ j : Fin L, α j*section5_hermite_wave j x) =
      oscillator_sample q g-∑ j : Fin L, (α j:ℂ) • discreteHermiteKet q j := by
  classical
  rw [show (∑ j : Fin L, (α j:ℂ) • discreteHermiteKet q j) =
      ∑ j : Fin L, (α j:ℂ) • oscillator_sample q (section5_hermite_wave j) by
    simp only [oscillator_sample_wave]]
  ext i
  let a := Real.sqrt (gridSpacing (2^q))
  let x := scalarGrid i
  change ((a*(g x-∑ j : Fin L, α j*section5_hermite_wave j x) : ℝ) : ℂ) =
    (oscillator_sample q g) i-((∑ j : Fin L, (α j:ℂ) • oscillator_sample q (section5_hermite_wave j)).ofLp i)
  push_cast
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · change (a:ℂ)*(g x:ℂ) = ((a*g x:ℝ):ℂ)
    push_cast
    rfl
  · simp only [WithLp.ofLp_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change (a:ℂ)*((α j:ℂ)*(section5_hermite_wave j x:ℂ)) =
      (α j:ℂ)*((a*section5_hermite_wave j x:ℝ):ℂ)
    push_cast
    ring
open scoped ENNReal

private theorem l2_product (f g : ℝ → ℝ) (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, |f x*g x|) ≤ Real.sqrt (∫ x, (f x)^2)*Real.sqrt (∫ x, (g x)^2) := by
  have E := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
    (by simpa using hf) (by simpa using hg)
  have hn : (1/(2:ℝ)) = 1/2 := rfl
  simp only [Real.norm_eq_abs,abs_mul,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at *
  exact E

theorem oscillator_residual_sample (q : ℕ) (g g' g'' : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt g (g' x) x)
    (h₂ : ∀ x, HasDerivAt g' (g'' x) x)
    (hc : Continuous g'')
    (hg : MemLp g 2) (hg' : MemLp g' 2) (hg'' : MemLp g'' 2) :
    ‖oscillator_sample q g‖^2 ≤
      (∫ x, (g x)^2) + (16*Real.pi/(2:ℝ)^q) *
        (Real.sqrt (∫ x, (g x)^2)*Real.sqrt (∫ x, (g'' x)^2)) := by
  let d (x : ℝ) := 2*g x*g' x
  let e (x : ℝ) := 2*(g' x)^2+2*g x*g'' x
  have hd (x : ℝ) : HasDerivAt (fun y => (g y)^2) (d x) x := by
    have H := (h₁ x).mul (h₁ x)
    change HasDerivAt (fun y => g y * g y) (g' x * g x + g x * g' x) x at H
    simpa [pow_two,d,show g' x*g x+g x*g' x = 2*g x*g' x by ring] using H
  have he (x : ℝ) : HasDerivAt d (e x) x := by
    have H := (((h₁ x).const_mul 2).mul (h₂ x))
    have E : 2*g' x*g' x+2*g x*g'' x = e x := by unfold e; ring
    exact E ▸ H
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have ce : Continuous e := by unfold e; fun_prop
  have I : Integrable (fun x => (g x)^2) := (memLp_two_iff_integrable_sq hg.1).mp hg
  have I' : Integrable (fun x => (g' x)^2) := (memLp_two_iff_integrable_sq hg'.1).mp hg'
  have I₁ : Integrable (fun x => g x*g'' x) := hg.integrable_mul hg''
  have I₂ : Integrable (fun x => g x*g' x) := hg.integrable_mul hg'
  have Ie : Integrable (fun x => |e x|) := by
    simpa [e,Pi.add_apply,mul_assoc] using ((I'.const_mul 2).add (I₁.const_mul 2)).abs
  have Z : (∫ x, g x*g'' x) = -(∫ x, g' x*g' x) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => h₁ x) (fun x _ => h₂ x)
      I₁ (hg'.integrable_mul hg') I₂
  have Z' : (∫ x, (g' x)^2) = -(∫ x, g x*g'' x) := by
    simpa only [pow_two,neg_neg] using (congrArg Neg.neg Z).symm
  have hB : (∫ x, (g' x)^2) ≤ (∫ x, |g x*g'' x|) := by
    rw [Z',← integral_neg]
    apply integral_mono I₁.neg I₁.abs
    exact fun _ => neg_le_abs _
  have HE : (∫ x, |e x|) ≤ 4*(∫ x, |g x*g'' x|) := by
    have H : (∫ x, |e x|) ≤ ∫ x, 2*(g' x)^2+2*|g x*g'' x| := by
      apply integral_mono Ie ((I'.const_mul 2).add (I₁.abs.const_mul 2))
      intro x
      unfold e
      refine (abs_add_le ..).trans_eq ?_
      rw [abs_of_nonneg (by positivity),mul_assoc,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      rfl
    rw [integral_add (I'.const_mul 2) (I₁.abs.const_mul 2),integral_const_mul,integral_const_mul] at H
    linarith
  have HB := HE.trans (mul_le_mul_of_nonneg_left (l2_product g g'' hg hg'') (by norm_num))
  refine (oscillator_sample_upper q g d e hd he ce Ie I).trans ?_
  have HH := mul_le_mul_of_nonneg_left HB (show 0 ≤ 4*Real.pi/(2:ℝ)^q by positivity)
  apply add_le_add_right
  exact HH.trans_eq (by ring)
private noncomputable def bulkLambda (k : ℕ) : ℝ := k+1/2

private noncomputable def bulkWindow (k : ℕ) : ℝ → ℝ :=
  cutoff ((8/5)*Real.sqrt (bulkLambda k)) ((9/5)*Real.sqrt (bulkLambda k))

private noncomputable def bulkTrial (k : ℕ) (x : ℝ) : ℝ :=
  (Complex.exp (-(bulkAngle (bulkLambda k) x:ℂ)*I)*bulkPolar k).re /
    Real.sqrt (bulkP (bulkLambda k) x)

private noncomputable def bulkProfile (K k : ℕ) (x : ℝ) : ℝ :=
  bulkWindow k x*(if k < K then section5_hermite_wave k x else bulkTrial k x)

private theorem bulk_window_bounds (k : ℕ) :
    ContDiff ℝ 2 (bulkWindow k) ∧ HasCompactSupport (bulkWindow k) ∧
    (∀ x, bulkWindow k x ∈ Icc 0 1) ∧
    (∀ x, |x| ≤ (8/5)*Real.sqrt (bulkLambda k) → bulkWindow k x = 1) ∧
    (∀ x, (9/5)*Real.sqrt (bulkLambda k) ≤ |x| → bulkWindow k x = 0) := by
  apply oscillator_cutoff
  · positivity
  · apply mul_lt_mul_of_pos_right (by norm_num)
    exact Real.sqrt_pos.mpr (by unfold bulkLambda; positivity)

private theorem bulk_trial_error (k : ℕ) (hk : 200 ≤ k) (x : ℝ)
    (hx : |x| ≤ (9/5)*Real.sqrt (bulkLambda k)) :
    |bulkTrial k x-section5_hermite_wave k x/‖bulkSeed k‖| ≤
      (144/bulkLambda k)/Real.sqrt (bulkP (bulkLambda k) x) := by
  let lam := bulkLambda k
  let p := bulkP lam x
  let u := Complex.exp (-(bulkAngle lam x:ℂ)*I)*bulkPolar k
  have hp : 0 < Real.sqrt p := Real.sqrt_pos.mpr ((show 0 < (2/5)*Real.sqrt lam by
    unfold lam bulkLambda; positivity).trans_le (p_pos (by unfold lam bulkLambda; positivity) hx))
  obtain ⟨hA,hseed⟩ := bulk_seed_polar k
  have H := oscillator_bulk_sample_error k hk x hx
  change |Real.sqrt p*section5_hermite_wave k x -
    (Complex.exp (-(bulkAngle lam x:ℂ)*I)*bulkSeed k).re| ≤ 144/lam*‖bulkSeed k‖ at H
  have Hseed : Complex.exp (-(bulkAngle lam x:ℂ)*I)*bulkSeed k =
      Complex.exp (-(bulkAngle lam x:ℂ)*I)*((‖bulkSeed k‖:ℂ)*bulkPolar k) := by
    exact congrArg (fun z : ℂ => Complex.exp (-(bulkAngle lam x:ℂ)*I)*z) hseed
  rw [Hseed] at H
  have E : (Complex.exp (-(bulkAngle lam x:ℂ)*I) * ((‖bulkSeed k‖:ℂ)*bulkPolar k)).re =
      ‖bulkSeed k‖*u.re := by
    change (Complex.exp (-(bulkAngle lam x:ℂ)*I) * ((‖bulkSeed k‖:ℂ)*bulkPolar k)).re =
      ‖bulkSeed k‖*(Complex.exp (-(bulkAngle lam x:ℂ)*I)*bulkPolar k).re
    rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [E] at H
  change |u.re/Real.sqrt p-section5_hermite_wave k x/‖bulkSeed k‖| ≤ _
  rw [show u.re/Real.sqrt p-section5_hermite_wave k x/‖bulkSeed k‖ =
    (‖bulkSeed k‖*u.re-Real.sqrt p*section5_hermite_wave k x)/(Real.sqrt p*‖bulkSeed k‖) by
      field_simp [hA.ne',hp.ne']]
  rw [abs_div,abs_of_pos (mul_pos hp hA),abs_sub_comm]
  apply (div_le_iff₀ (mul_pos hp hA)).mpr
  change _ ≤ (144/lam)/(Real.sqrt p)*(Real.sqrt p*‖bulkSeed k‖)
  exact H.trans_eq (by field_simp [hp.ne'] <;> ring)

private theorem bulk_trimmed_mass (k : ℕ) :
    7/32 ≤ ∫ x, bulkWindow k x*(section5_hermite_wave k x)^2 := by
  let r := (8/5)*Real.sqrt (bulkLambda k)
  let χ := bulkWindow k
  let f := section5_hermite_wave k
  let J := Icc (-r) r
  have hW := bulk_window_bounds k
  have hi : Integrable (fun x => (f x)^2) := by
    simpa [f,pow_two] using (section5_hermite_wave_integrable_product k k)
  have hc : Continuous χ := hW.1.continuous
  have hiχ : Integrable (fun x => χ x*(f x)^2) := hi.mono'
    (hc.mul ((section5_hermite_wave_continuous k).pow 2)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      change ‖χ x*(f x)^2‖ ≤ (f x)^2
      have hw : χ x ∈ Icc (0:ℝ) 1 := hW.2.2.1 x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hw.2)
  have E : (∫ x in J, (f x)^2) = ∫ x in J, χ x*(f x)^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have H := hW.2.2.2.1 x (abs_le.mpr hx)
    change (f x)^2 = χ x*(f x)^2
    rw [show χ x=1 from H,one_mul]
  have F := setIntegral_le_integral (s := J) hiχ (ae_of_all _ fun x => mul_nonneg (hW.2.2.1 x).1 (sq_nonneg (f x)))
  exact (oscillator_mass_away_turning_point k).trans (E.trans_le F)

theorem oscillator_profile_positive_overlap :
    ∃ (K : ℕ) (b : ℝ), 200 ≤ K ∧ 0 < b ∧
      ∀ k : ℕ, b ≤ ∫ x, section5_hermite_wave k x*bulkProfile K k x := by
  let A := 1+Real.sqrt (Real.sqrt 2*phi 0)
  let b := 7/(64*A)
  let K := max 200 ⌈432/b⌉₊
  have hA : 0 < A := by dsimp [A]; positivity
  have hA₁ : (1:ℝ) ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨K,b,le_max_left _ _,hb,?_⟩
  intro k
  let f := section5_hermite_wave k
  let χ := bulkWindow k
  by_cases hk : k < K
  · have h : b ≤ 7/32 := by
      unfold b
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    refine h.trans ((bulk_trimmed_mass k).trans_eq ?_)
    apply integral_congr_ae
    filter_upwards [] with x
    unfold bulkProfile
    rw [if_pos hk]
    ring
  · have hk' : 200 ≤ k := (le_max_left _ _).trans (le_of_not_gt hk)
    let lam := bulkLambda k
    let s := (9/5)*Real.sqrt lam
    let J := Icc (-s) s
    let u := bulkTrial k
    let a := ‖bulkSeed k‖
    let e (x : ℝ) := χ x*(u x-f x/a)
    have ha : 0 < a := (bulk_seed_polar k).1
    have haA : a ≤ A := (bulk_seed_upper k).trans (by dsimp [A]; linarith)
    have hlam : 0 < lam := by unfold lam bulkLambda; positivity
    have hK : 432/b ≤ lam := by
      have HK := Nat.le_ceil (432/b)
      have HK' : (⌈432/b⌉₊:ℝ) ≤ (k:ℝ) := by
        exact_mod_cast ((le_max_right 200 ⌈432/b⌉₊).trans (le_of_not_gt hk))
      exact (HK.trans HK').trans (by unfold lam bulkLambda; linarith)
    have hχ := bulk_window_bounds k
    have cχ := hχ.1.continuous
    have em : Measurable e := by
      unfold e χ u bulkTrial bulkAngle bulkP bulkLambda
      have hf := (section5_hermite_wave_continuous k).measurable
      have hχ := cχ.measurable
      fun_prop
    have hp : 0 < (2/5)*Real.sqrt lam := by positivity
    let C₀ := (144/lam)^2 / ((2/5)*Real.sqrt lam)
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have eB (x : ℝ) : (e x)^2 ≤ J.indicator (fun _ => C₀) x := by
      by_cases h : x ∈ J
      · have hx : |x| ≤ s := abs_le.mpr h
        have Hp := p_pos hlam hx
        have H := bulk_trial_error k hk' x hx
        have H' : |e x| ≤ (144/lam)/Real.sqrt (bulkP lam x) := by
          unfold e
          rw [abs_mul,abs_of_nonneg (hχ.2.2.1 x).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hχ.2.2.1 x).2).trans H
        have Hd := pow_le_pow_left₀ (abs_nonneg _) H' 2
        rw [sq_abs,div_pow,Real.sq_sqrt (hp.le.trans Hp)] at Hd
        rw [indicator_of_mem h]
        exact Hd.trans (div_le_div_of_nonneg_left (sq_nonneg _) hp Hp)
      · have hx : s ≤ |x| := le_of_not_ge (fun H => h (abs_le.mp H))
        have H₀ := hχ.2.2.2.2 x hx
        rw [indicator_of_notMem h]
        simp [e,χ,H₀]
    have hiB : Integrable (J.indicator (fun _ : ℝ => C₀)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [J,Real.volume_Icc]))
    have hie : Integrable (fun x => (e x)^2) := hiB.mono' (em.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (e x))] using eB x)
    have hIe : (∫ x, (e x)^2) ≤ (432/lam)^2 := by
      refine (integral_mono hie hiB eB).trans_eq ?_
      rw [integral_indicator measurableSet_Icc]
      have hs : 0 ≤ s := by unfold s; positivity
      simp only [J,setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (show 0 ≤ s-(-s) by linarith),smul_eq_mul]
      dsimp [s,C₀]
      field_simp [hlam.ne',(Real.sqrt_pos.mpr hlam).ne'] <;> ring
    have ff : MemLp f 2 := (memLp_two_iff_integrable_sq (section5_hermite_wave_continuous k).aestronglyMeasurable).mpr
      (by simpa [f,pow_two] using (section5_hermite_wave_integrable_product k k))
    have fe : MemLp e 2 := (memLp_two_iff_integrable_sq em.aestronglyMeasurable).mpr hie
    have hfn : (∫ x, (f x)^2) = 1 := by
      simpa [f,pow_two] using
        (section5_wave_sum_product_integral (ι := Unit) (κ := Unit)
          (fun _ => 1) (fun _ => 1) (fun _ => k) (fun _ => k))
    have hfe : (∫ x, |f x*e x|) ≤ b := by
      refine (l2_product f e ff fe).trans ?_
      rw [hfn,Real.sqrt_one,one_mul]
      refine (Real.sqrt_le_sqrt hIe).trans ?_
      rw [Real.sqrt_sq (by positivity)]
      exact (div_le_iff₀ hlam).mpr ((div_le_iff₀ hb).mp hK |>.trans_eq (mul_comm lam b))
    have Htrim := bulk_trimmed_mass k
    have Itrim : Integrable (fun x => χ x*(f x)^2) := by
      apply ((memLp_two_iff_integrable_sq ff.1).mp ff).mono'
        (cχ.mul ((section5_hermite_wave_continuous k).pow 2)).aestronglyMeasurable
      filter_upwards [] with x
      change ‖χ x*(f x)^2‖ ≤ (f x)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hχ.2.2.1 x).1 (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (hχ.2.2.1 x).2
    have Ierr : Integrable (fun x => f x*e x) := ff.integrable_mul fe
    have Hsigned : -(∫ x, |f x*e x|) ≤ ∫ x, f x*e x := by
      rw [← integral_neg]
      exact integral_mono Ierr.abs.neg Ierr (fun x => neg_abs_le _)
    have HD : (∫ x, f x*bulkProfile K k x) =
        (∫ x, χ x*(f x)^2)/a + ∫ x, f x*e x := by
      rw [← integral_div,← integral_add (Itrim.div_const a) Ierr]
      apply integral_congr_ae
      filter_upwards [] with x
      unfold bulkProfile
      rw [if_neg hk]
      unfold e
      ring
    have hgood : 2*b ≤ (∫ x, χ x*(f x)^2)/a := by
      apply (le_div_iff₀ ha).mpr
      have H : 2*b*A = 7/32 := by dsimp [b]; field_simp [hA.ne']; ring
      exact ((mul_le_mul_of_nonneg_left haA (by positivity : 0 ≤ 2*b)).trans_eq H).trans Htrim
    change b ≤ ∫ x, f x*bulkProfile K k x
    rw [HD]
    linarith

private noncomputable def bulkBase (u : ℝ) : ℝ :=
  cutoff (8/5) (9/5) u / Real.sqrt (bulkP 1 u)

private noncomputable def bulkTheta (u : ℝ) : ℝ :=
  cutoff (19/10) (39/20) u * bulkAngle 1 u

private theorem cutoff_smooth_mul (r s : ℝ) (hr : 0 ≤ r) (hs : r < s) {g : ℝ → ℝ}
    (hg : ∀ x, |x| ≤ s → ContDiffAt ℝ 2 g x) :
    ContDiff ℝ 2 (fun x => cutoff r s x*g x) ∧ HasCompactSupport (fun x => cutoff r s x*g x) := by
  obtain ⟨hc,hsup,_,_,hzero⟩ := oscillator_cutoff r s hr hs
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hsup.mul_right⟩
  intro x
  by_cases hx : |x| ≤ s
  · exact hc.contDiffAt.mul (hg x hx)
  · have H : ∀ᶠ y in 𝓝 x, s < |y| :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx)))
    exact (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ => (0:ℝ)) x).congr_of_eventuallyEq
      (H.mono fun y hy => by
        change cutoff r s y*g y = 0
        rw [hzero y hy.le,zero_mul])

private theorem bulk_oscillation_smooth {x : ℝ} (h : |x| < 2) :
    ContDiffAt ℝ 2 (bulkAngle 1) x ∧ ContDiffAt ℝ 2 (fun y => (Real.sqrt (bulkP 1 y))⁻¹) x := by
  have hx : 0 < 1-x^2/4 := by
    have H := (sq_lt_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 2)).mpr h
    rw [sq_abs] at H
    linarith
  have hxs : 0 < bulkP 1 x := Real.sqrt_pos.mpr hx
  have H : ContDiffAt ℝ 2 (fun y : ℝ => 1-y^2/4) x := by fun_prop
  have hP : ContDiffAt ℝ 2 (bulkP 1) x := H.sqrt hx.ne'
  have ha : x/2 ≠ (-1:ℝ) := by
    have hl := (abs_lt.mp h).1
    intro hh
    linarith
  have hb : x/2 ≠ (1:ℝ) := by
    have hu := (abs_lt.mp h).2
    intro hh
    linarith
  have harc : ContDiffAt ℝ 2 (fun y : ℝ => Real.arcsin (y/2)) x := by
    have H₀ : ContDiffAt ℝ 2 (fun y : ℝ => y/2) x := by fun_prop
    have H₁ : ContDiffAt ℝ 2 Real.arcsin ((fun y : ℝ => y/2) x) :=
      Real.contDiffAt_arcsin ha hb
    exact ContDiffAt.comp (g := Real.arcsin) (f := fun y : ℝ => y/2) x H₁ H₀
  refine ⟨?_,(hP.sqrt hxs.ne').inv (Real.sqrt_pos.mpr hxs).ne'⟩
  have H' : bulkAngle 1 = fun y => y/2*bulkP 1 y+Real.arcsin (y/2) := by
    funext y
    simp [bulkAngle]
  rw [H']
  exact ((by fun_prop : ContDiffAt ℝ 2 (fun y : ℝ => y/2) x).mul hP).add harc

private theorem bulkBase_regular : ContDiff ℝ 2 bulkBase ∧ HasCompactSupport bulkBase := by
  have H := cutoff_smooth_mul (8/5) (9/5) (by norm_num) (by norm_num)
    (g := fun y => (Real.sqrt (bulkP 1 y))⁻¹) (fun x h => (bulk_oscillation_smooth
      (h.trans_lt (by norm_num))).2)
  have E : bulkBase = fun x => cutoff (8/5) (9/5) x*(Real.sqrt (bulkP 1 x))⁻¹ := by funext x; exact div_eq_mul_inv _ _
  rw [E]
  exact H

private theorem bulkTheta_regular : ContDiff ℝ 2 bulkTheta ∧ HasCompactSupport bulkTheta := by
  exact cutoff_smooth_mul (19/10) (39/20) (by norm_num) (by norm_num)
    (g := bulkAngle 1) (fun _ h => (bulk_oscillation_smooth (h.trans_lt (by norm_num))).1)

private theorem bulkBase_off (u : ℝ) (h : 9/5 ≤ |u|) : bulkBase u = 0 := by
  unfold bulkBase
  rw [(oscillator_cutoff (8/5) (9/5) (by norm_num) (by norm_num)).2.2.2.2 u h,zero_div]

private theorem bulkTheta_eq (u : ℝ) (h : |u| ≤ 9/5) : bulkTheta u = bulkAngle 1 u := by
  unfold bulkTheta
  rw [(oscillator_cutoff (19/10) (39/20) (by norm_num) (by norm_num)).2.2.2.1 u (h.trans (by norm_num)),one_mul]

private theorem window_scale (k : ℕ) (x : ℝ) :
    bulkWindow k x = cutoff (8/5) (9/5) (x/Real.sqrt (bulkLambda k)) := by
  have hr : 0 < Real.sqrt (bulkLambda k) := Real.sqrt_pos.mpr (by unfold bulkLambda; positivity)
  unfold bulkWindow cutoff
  congr 2
  field_simp [hr.ne'] <;> ring

private theorem trial_scale (k : ℕ) (x : ℝ) :
    let r := Real.sqrt (bulkLambda k)
    let u := x/r
    bulkWindow k x*bulkTrial k x =
      (Real.sqrt r)⁻¹ * bulkBase u * (Complex.exp (-(bulkLambda k * bulkTheta u:ℝ)*I)*bulkPolar k).re := by
  intro r u
  have hLam : 0 < bulkLambda k := by unfold bulkLambda; positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hLam
  have hr₂ : r^2 = bulkLambda k := Real.sq_sqrt hLam.le
  rw [window_scale]
  change cutoff (8/5) (9/5) u * bulkTrial k x = _
  by_cases hu : |u| ≤ 9/5
  · rw [bulkTheta_eq u hu]
    have Hp : bulkP (bulkLambda k) x = r*bulkP 1 u := by
      unfold bulkP
      have E : bulkLambda k-x^2/4 = r^2*(1-u^2/4) := by
        unfold u
        rw [← hr₂]
        field_simp [hr.ne'] <;> ring
      rw [E,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
    have Hθ : bulkAngle (bulkLambda k) x = bulkLambda k*bulkAngle 1 u := by
      unfold bulkAngle
      rw [Hp]
      change x/2*(r*bulkP 1 u)+bulkLambda k*Real.arcsin (x/(2*r)) =
        bulkLambda k*(u/2*bulkP 1 u+1*Real.arcsin (u/(2*Real.sqrt 1)))
      rw [Real.sqrt_one,mul_one,one_mul,show x/(2*r) = u/2 by unfold u; ring]
      rw [← hr₂]
      unfold u
      field_simp [hr.ne'] <;> ring
    unfold bulkTrial bulkBase
    rw [Hθ,Hp,Real.sqrt_mul hr.le]
    rw [← div_div]
    simp only [div_eq_mul_inv]
    ring
  · have H0 : cutoff (8/5) (9/5) u = 0 :=
      (oscillator_cutoff (8/5) (9/5) (by norm_num) (by norm_num)).2.2.2.2 u (le_of_not_ge hu)
    rw [H0,bulkBase_off u (le_of_not_ge hu)]
    simp
private noncomputable def trigF (b : Bool) (x : ℝ) : ℝ :=
  if b then Real.sin x else Real.cos x

private noncomputable def trigF' (b : Bool) (x : ℝ) : ℝ :=
  if b then Real.cos x else -Real.sin x

private theorem trig_deriv (b : Bool) (x : ℝ) :
    HasDerivAt (trigF b) (trigF' b x) x := by
  cases b
  · exact Real.hasDerivAt_cos x
  · exact Real.hasDerivAt_sin x

private theorem trig_deriv₂ (b : Bool) (x : ℝ) :
    HasDerivAt (trigF' b) (-trigF b x) x := by
  cases b
  · exact (Real.hasDerivAt_sin x).neg
  · exact Real.hasDerivAt_cos x

private theorem trig_bound (b : Bool) (x : ℝ) : |trigF b x| ≤ 1 ∧ |trigF' b x| ≤ 1 := by
  cases b <;> exact ⟨by simp [trigF,Real.abs_sin_le_one,Real.abs_cos_le_one],
    by simp [trigF',Real.abs_sin_le_one,Real.abs_cos_le_one]⟩

private theorem trig_oscillation (k : ℕ) (u : ℝ) :
    (Complex.exp (-(bulkLambda k*bulkTheta u:ℝ)*I)*bulkPolar k).re =
      (-1:ℝ)^(k/2)*trigF (decide (k%2≠0)) (bulkLambda k*bulkTheta u) := by
  let c : ℝ := (-1)^(k/2)
  have hc : ((-1:ℂ)^(k/2)) = (c:ℂ) := by simp [c,Complex.ofReal_pow]
  unfold bulkPolar
  rw [show (↑(-1:ℝ):ℂ)^(k/2) = (c:ℂ) by push_cast; exact hc]
  change _ = c*trigF (decide (k%2≠0)) (bulkLambda k*bulkTheta u)
  by_cases hk : k%2=0
  · simp [trigF,hk,Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg,mul_comm]
  · simp [trigF,hk,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,Real.sin_neg]
    ring

private theorem c2_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have H : ContDiff ℝ ((1:WithTop ℕ∞)+1) f := by norm_num <;> exact hf
  exact ContDiff.deriv' H

private theorem compact_c2_bounds (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B ∧ |deriv f x| ≤ B ∧
      |deriv (deriv f) x| ≤ B ∧ |deriv g x| ≤ B ∧ |deriv (deriv g) x| ≤ B := by
  have f₂ := c2_deriv f hf
  have g₂ := c2_deriv g hg
  obtain ⟨a,ha⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨b,hb⟩ := hfc.deriv.exists_bound_of_continuous f₂.continuous
  obtain ⟨c,hc⟩ := hfc.deriv.deriv.exists_bound_of_continuous (f₂.continuous_deriv (by norm_num))
  obtain ⟨d,hd⟩ := hgc.deriv.exists_bound_of_continuous g₂.continuous
  obtain ⟨e,he⟩ := hgc.deriv.deriv.exists_bound_of_continuous (g₂.continuous_deriv (by norm_num))
  let B := max 1 (max a (max b (max c (max d e))))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro x
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs,← Real.norm_eq_abs,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(ha x).trans (le_max_left _ _ |>.trans (le_max_right _ _)),
    (hb x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (hc x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (hd x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
    (he x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))⟩

private theorem raw_bulk_bounds (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 1 ≤ B)
    (hBounds : ∀ x : ℝ, |bulkBase x| ≤ B ∧ |deriv bulkBase x| ≤ B ∧
      |deriv (deriv bulkBase) x| ≤ B ∧ |deriv bulkTheta x| ≤ B ∧
      |deriv (deriv bulkTheta) x| ≤ B) :
    let F (x : ℝ) := bulkWindow k x*bulkTrial k x
    let r := Real.sqrt (bulkLambda k)
    ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      (∀ x, |F x| ≤ B/Real.sqrt r) ∧
      (∀ x, |deriv (deriv F) x| ≤ (B+3*B^2+B^3)*bulkLambda k/Real.sqrt r) := by
  intro F r
  let lam := bulkLambda k
  let b := decide (k%2≠0)
  let σ : ℝ := (-1)^(k/2)
  let A := bulkBase
  let θ := bulkTheta
  let U (v : ℝ) := σ*(trigF b (lam*θ v))
  let U₁ (v : ℝ) := σ*(trigF' b (lam*θ v)*(lam*deriv θ v))
  let U₂ (v : ℝ) := σ*(-trigF b (lam*θ v)*(lam*deriv θ v)^2+
    trigF' b (lam*θ v)*(lam*deriv (deriv θ) v))
  let V (v : ℝ) := A v*U v
  let V₁ (v : ℝ) := deriv A v*U v + A v*U₁ v
  let V₂ (v : ℝ) := deriv (deriv A) v*U v + 2*deriv A v*U₁ v + A v*U₂ v
  let h (x : ℝ) := x/r
  have hlam₁ : 1 ≤ lam := by
    have H : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold lam bulkLambda
    linarith
  have hlam : 0 < lam := zero_lt_one.trans_le hlam₁
  have hr : 0 < r := Real.sqrt_pos.mpr hlam
  have hr₂ : r^2 = lam := Real.sq_sqrt hlam.le
  have hσ : |σ| = 1 := by simp [σ,abs_pow]
  have hF : F = fun x => (Real.sqrt r)⁻¹*V (h x) := by
    funext x
    have H := trial_scale k x
    dsimp only at H
    rw [trig_oscillation] at H
    simpa only [F,V,A,U,h,σ,b,lam,θ,mul_assoc] using H
  have hA := bulkBase_regular.1
  have hθ := bulkTheta_regular.1
  have hA₂ := c2_deriv bulkBase hA
  have hθ₂ := c2_deriv bulkTheta hθ
  have D₁ (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (v : ℝ) :
      HasDerivAt f (deriv f v) v := (hf.differentiable (by norm_num) v).hasDerivAt
  have D₂ (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (v : ℝ) :
      HasDerivAt f (deriv f v) v := (hf.differentiable (by norm_num) v).hasDerivAt
  have dU (v : ℝ) : HasDerivAt U (U₁ v) v := by
    have H := ((trig_deriv b (lam*θ v)).comp v ((D₁ θ hθ v).const_mul lam)).const_mul σ
    exact H
  have dU₁ (v : ℝ) : HasDerivAt U₁ (U₂ v) v := by
    have H := (((trig_deriv₂ b (lam*θ v)).comp v ((D₁ θ hθ v).const_mul lam)).mul
      ((D₂ (deriv θ) hθ₂ v).const_mul lam)).const_mul σ
    have E : σ*((-trigF b (lam*θ v)*(lam*deriv θ v))*(lam*deriv θ v)+
        trigF' b (lam*θ v)*(lam*deriv (deriv θ) v)) = U₂ v := by unfold U₂; ring
    exact E ▸ H
  have dV (v : ℝ) : HasDerivAt V (V₁ v) v := (D₁ A hA v).mul (dU v)
  have dV₁ (v : ℝ) : HasDerivAt V₁ (V₂ v) v := by
    have H := ((D₂ (deriv A) hA₂ v).mul (dU v)).add ((D₁ A hA v).mul (dU₁ v))
    have E : deriv (deriv A) v*U v+deriv A v*U₁ v+
        (deriv A v*U₁ v+A v*U₂ v) = V₂ v := by unfold V₂; ring
    exact E ▸ H
  have dh (x : ℝ) : HasDerivAt h r⁻¹ x := by
    simpa using (hasDerivAt_id x).div_const r
  have dF (x : ℝ) : HasDerivAt F ((Real.sqrt r)⁻¹*(V₁ (h x)*r⁻¹)) x := by
    rw [hF]
    exact ((dV (h x)).comp x (dh x)).const_mul (Real.sqrt r)⁻¹
  have dF₂ (x : ℝ) :
      HasDerivAt (deriv F) ((Real.sqrt r)⁻¹*((V₂ (h x)*r⁻¹)*r⁻¹)) x := by
    rw [funext fun x => (dF x).deriv]
    exact ((((dV₁ (h x)).comp x (dh x)).mul_const r⁻¹).const_mul (Real.sqrt r)⁻¹)
  have cU : ContDiff ℝ 2 U := by
    have hθ' : ContDiff ℝ 2 (fun x => lam*θ x) := contDiff_const.mul hθ
    have H : ContDiff ℝ 2 (trigF b) := by
      cases b
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    exact contDiff_const.mul (H.comp hθ')
  have cF : ContDiff ℝ 2 F := by
    rw [hF]
    have hc : ContDiff ℝ 2 h := by unfold h; fun_prop
    exact contDiff_const.mul ((hA.mul cU).comp hc)
  have hSupp : HasCompactSupport F := by
    apply HasCompactSupport.intro (K := Icc (-((9/5)*r)) ((9/5)*r)) isCompact_Icc
    intro x hx
    have H : (9/5)*r ≤ |x| := by
      exact le_of_not_ge (fun hh => hx (abs_le.mp hh))
    unfold F
    rw [(bulk_window_bounds k).2.2.2.2 x H,zero_mul]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hU (v : ℝ) : |U v| ≤ 1 ∧ |U₁ v| ≤ lam*B ∧ |U₂ v| ≤ (lam*B)^2+lam*B := by
    obtain ⟨H₀,H₁⟩ := trig_bound b (lam*θ v)
    obtain ⟨_,_,_,hθ₁,hθ₂⟩ := hBounds v
    have hθn : |lam*deriv θ v| ≤ lam*B := by
      rw [abs_mul,abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left hθ₁ hlam.le
    have hθd : |lam*deriv (deriv θ) v| ≤ lam*B := by
      rw [abs_mul,abs_of_pos hlam]
      exact mul_le_mul_of_nonneg_left hθ₂ hlam.le
    constructor
    · simpa only [U,abs_mul,hσ,one_mul] using H₀
    constructor
    · have hθn' : lam*|deriv θ v| ≤ lam*B := mul_le_mul_of_nonneg_left hθ₁ hlam.le
      simp only [U₁,abs_mul,hσ,one_mul,abs_of_pos hlam]
      exact (mul_le_of_le_one_left (show 0 ≤ lam*|deriv θ v| by positivity) H₁).trans hθn'
    · simp only [U₂,abs_mul,hσ,one_mul]
      refine (abs_add_le ..).trans ?_
      apply add_le_add
      · rw [abs_mul,abs_neg,abs_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) H₀).trans (pow_le_pow_left₀ (abs_nonneg _) hθn 2)
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) H₁).trans hθd
  refine ⟨cF,hSupp,?_,?_⟩
  · intro x
    rw [hF]
    simp only [V,abs_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg r)]
    have H : |A (h x)| * |U (h x)| ≤ B :=
      (mul_le_of_le_one_right (abs_nonneg _) (hU (h x)).1).trans (hBounds (h x)).1
    rw [div_eq_mul_inv,mul_comm B]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  · intro x
    let v := h x
    obtain ⟨a₀,a₁,a₂,_,_⟩ := hBounds v
    obtain ⟨u₀,u₁,u₂⟩ := hU v
    have H : |V₂ v| ≤ lam^2*(B+3*B^2+B^3) := by
      unfold V₂
      refine (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl) |>.trans ?_
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have h₀ := mul_le_mul a₂ u₀ (abs_nonneg _) hB0
      have h₁ := mul_le_mul a₁ u₁ (abs_nonneg _) hB0
      have h₂ := mul_le_mul a₀ u₂ (abs_nonneg _) hB0
      have hL₂ : lam ≤ lam^2 := by nlinarith
      have hL₁ : 1 ≤ lam^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hL₂ (sq_nonneg B),
        mul_le_mul_of_nonneg_right hL₁ hB0]
    rw [(dF₂ x).deriv]
    change |(Real.sqrt r)⁻¹*((V₂ v*r⁻¹)*r⁻¹)| ≤ _
    rw [abs_mul,abs_mul,abs_mul,abs_inv,abs_inv,abs_of_pos hr,abs_of_pos (Real.sqrt_pos.mpr hr)]
    have E : r⁻¹*r⁻¹ = lam⁻¹ := by rw [← pow_two,inv_pow,hr₂]
    calc
      _ = (Real.sqrt r)⁻¹ * lam⁻¹ * |V₂ v| := by rw [← E]; ring
      _ ≤ (Real.sqrt r)⁻¹ * lam⁻¹ * (lam^2*(B+3*B^2+B^3)) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by
        change _ = (B+3*B^2+B^3)*lam/Real.sqrt r
        field_simp [hlam.ne'] <;> ring

private theorem squared_mass_interval (f : ℝ → ℝ) (hf : Continuous f) (s M : ℝ)
    (hs : 0 ≤ s) (hM : 0 ≤ M) (hSupp : ∀ x, |x| > s → f x = 0)
    (hBound : ∀ x, |f x| ≤ M) : (∫ x, (f x)^2) ≤ 2*s*M^2 := by
  let J := Icc (-s) s
  have hJ : MeasurableSet J := measurableSet_Icc
  have H (x : ℝ) : (f x)^2 = J.indicator (fun x => (f x)^2) x := by
    by_cases h : x ∈ J
    · rw [indicator_of_mem h]
    · have h' : s < |x| := lt_of_not_ge (fun hx => h (abs_le.mp hx))
      rw [indicator_of_notMem h,hSupp x h']
      norm_num
  have hi : IntegrableOn (fun x => (f x)^2) J := (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  nth_rw 1 [funext H]
  rw [integral_indicator hJ]
  have hb : (∫ x in J, (f x)^2) ≤ ∫ x in J, M^2 := by
    apply setIntegral_mono_on hi (integrableOn_const (by simp [J,Real.volume_Icc])) hJ
    intro x _
    have H := pow_le_pow_left₀ (abs_nonneg (f x)) (hBound x) 2
    simpa [sq_abs] using H
  refine hb.trans_eq ?_
  simp only [setIntegral_const,J,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (show 0 ≤ s-(-s) by linarith),smul_eq_mul]
  ring

private theorem profile_support_large (k : ℕ) :
    tsupport (fun x => bulkWindow k x*bulkTrial k x) ⊆
      Icc (-((9/5)*Real.sqrt (bulkLambda k))) ((9/5)*Real.sqrt (bulkLambda k)) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra H
  have h₀ : (9/5)*Real.sqrt (bulkLambda k) ≤ |x| :=
    le_of_not_ge (fun hh => H (abs_le.mp hh))
  exact hx (by simp [(bulk_window_bounds k).2.2.2.2 x h₀])

private theorem large_profile_l2 (k : ℕ) (hk : 1 ≤ k) (B : ℝ) (hB : 1 ≤ B)
    (hBounds : ∀ x : ℝ, |bulkBase x| ≤ B ∧ |deriv bulkBase x| ≤ B ∧
      |deriv (deriv bulkBase) x| ≤ B ∧ |deriv bulkTheta x| ≤ B ∧
      |deriv (deriv bulkTheta) x| ≤ B) :
    let F (x : ℝ) := bulkWindow k x*bulkTrial k x
    let C := B+3*B^2+B^3
    ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
      (∫ x, (F x)^2) ≤ (2*B)^2 ∧
      Real.sqrt (∫ x, (-deriv (deriv F) x+(x^2/4-1/2)*F x)^2) ≤ (4*(C+2*B))*((k:ℝ)+1) ∧
      Real.sqrt (∫ x, (deriv (deriv F) x)^2) ≤ (4*C)*((k:ℝ)+1) := by
  intro F C
  let lam := bulkLambda k
  let r := Real.sqrt lam
  let s := (9/5)*r
  let J := Icc (-s) s
  have hLam : 0 < lam := by unfold lam bulkLambda; positivity
  have hLam₁ : 1 ≤ lam := by
    have H : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold lam bulkLambda
    linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hLam
  have hr₂ : r^2 = lam := Real.sq_sqrt hLam.le
  have hs : 0 ≤ s := by unfold s; positivity
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hf,hfc,hn,hN₂⟩ := raw_bulk_bounds k hk B hB hBounds
  let D₂ := deriv (deriv F)
  let W (x : ℝ) := -D₂ x+(x^2/4-1/2)*F x
  have hFoff (x : ℝ) (hx : s < |x|) : F x = 0 := by
    unfold F
    rw [(bulk_window_bounds k).2.2.2.2 x hx.le,zero_mul]
  have hD₂off (x : ℝ) (hx : s < |x|) : D₂ x = 0 := by
    apply deriv_of_notMem_tsupport
    intro H
    exact (not_le_of_gt hx) (abs_le.mpr ((profile_support_large k) (tsupport_deriv_subset H)))
  have hWoff (x : ℝ) (hx : s < |x|) : W x = 0 := by unfold W; rw [hD₂off x hx,hFoff x hx]; simp
  have hW (x : ℝ) : |W x| ≤ (C+2*B)*lam/Real.sqrt r := by
    by_cases hx : s < |x|
    · rw [hWoff x hx,abs_zero]
      positivity
    · have hx₀ : |x| ≤ s := le_of_not_gt hx
      have hₓ := pow_le_pow_left₀ (abs_nonneg x) hx₀ 2
      rw [sq_abs,show s^2 = (81/25)*lam by unfold s; rw [mul_pow,hr₂]; norm_num] at hₓ
      have hh : |x^2/4-1/2| ≤ 2*lam := by
        rw [abs_le]
        constructor <;> nlinarith
      have h₁ : |x^2/4-1/2| * |F x| ≤ 2*lam*(B/Real.sqrt r) :=
        mul_le_mul hh (hn x) (abs_nonneg _) (by positivity : 0 ≤ 2*lam)
      unfold W
      refine (abs_add_le ..).trans ?_
      rw [abs_neg,abs_mul]
      change |D₂ x|+|x^2/4-1/2| * |F x| ≤ _
      have h₂ : |D₂ x| ≤ C*lam/Real.sqrt r := hN₂ x
      exact (add_le_add h₂ h₁).trans_eq (by ring)
  have hdCont : Continuous D₂ := (c2_deriv F hf).continuous_deriv (by norm_num)
  have hwCont : Continuous W := by
    unfold W
    have fc := hf.continuous
    fun_prop
  have norm_bound (P : ℝ → ℝ) (hP : Continuous P) (hOff : ∀ x, s < |x| → P x = 0)
      (A : ℝ) (hA : 0 ≤ A) (hM : ∀ x, |P x| ≤ A/Real.sqrt r) :
      (∫ x, (P x)^2) ≤ (2*A)^2 := by
    have HH := squared_mass_interval P hP s (A/Real.sqrt r) hs (by positivity) hOff hM
    refine HH.trans ?_
    have h : 2*s*(A/Real.sqrt r)^2 = (18/5)*A^2 := by
      unfold s
      rw [div_pow,Real.sq_sqrt hr.le]
      field_simp [hr.ne'] <;> ring
    rw [h]
    nlinarith [sq_nonneg A]
  have Hf := norm_bound F hf.continuous hFoff B hB₀ hn
  have Hd := norm_bound D₂ hdCont hD₂off (C*lam) (by positivity) hN₂
  have Hw := norm_bound W hwCont hWoff ((C+2*B)*lam) (by positivity) hW
  have h₀ : lam ≤ (k:ℝ)+1 := by unfold lam bulkLambda; linarith
  refine ⟨hf,hfc,Hf,?_,?_⟩
  · have H := (Real.sqrt_le_sqrt Hw).trans_eq (Real.sqrt_sq (show 0 ≤ 2*((C+2*B)*lam) by positivity))
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ C+2*B by positivity)])
  · have H := (Real.sqrt_le_sqrt Hd).trans_eq (Real.sqrt_sq (show 0 ≤ 2*(C*lam) by positivity))
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left h₀ hC])

private theorem hermite_wave_c2 (k : ℕ) : ContDiff ℝ 2 (section5_hermite_wave k) := by
  let f := section5_hermite_wave k
  have H (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (qht_wave_hasDerivAt k x).differentiableAt.hasDerivAt
  have H₂ (x : ℝ) := qht_hermite_bulk_ode k x
  have E : Continuous (deriv (deriv f)) := by
    have e : deriv (deriv f) = fun x => (x^2/4-((k:ℝ)+1/2))*f x := funext (fun x => (H₂ x).deriv)
    rw [e]
    have hc : Continuous f := section5_hermite_wave_continuous k
    fun_prop
  change ContDiff ℝ ((1:WithTop ℕ∞)+1) f
  apply (contDiff_succ_iff_deriv).2
  refine ⟨fun x => (H x).differentiableAt,by norm_num,?_⟩
  change ContDiff ℝ ((0:WithTop ℕ∞)+1) (deriv f)
  apply (contDiff_succ_iff_deriv).2
  exact ⟨fun x => (H₂ x).differentiableAt,by norm_num,contDiff_zero.mpr E⟩

private theorem small_profile_regular (K k : ℕ) (hk : k < K) :
    ContDiff ℝ 2 (bulkProfile K k) ∧ HasCompactSupport (bulkProfile K k) := by
  have H : bulkProfile K k = fun x => bulkWindow k x*section5_hermite_wave k x := by
    funext x
    simp [bulkProfile,hk]
  rw [H]
  exact ⟨(bulk_window_bounds k).1.mul (hermite_wave_c2 k), (bulk_window_bounds k).2.1.mul_right⟩

theorem oscillator_profile_analytic_certificate :
    ∃ (K : ℕ) (b R H S A : ℝ), 0 < b ∧ 0 < R ∧ 0 < H ∧ 0 < S ∧ 0 < A ∧
      ∀ k : ℕ,
        let f := bulkProfile K k
        ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∫ x, (f x)^2) ≤ R^2 ∧
        Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2) ≤ H*((k:ℝ)+1) ∧
        Real.sqrt (∫ x, (deriv (deriv f) x)^2) ≤ S*((k:ℝ)+1) ∧
        (∀ x, |f x| ≤ A/Real.sqrt (Real.sqrt (bulkLambda k))) ∧
        b ≤ ∫ x, section5_hermite_wave k x*f x := by
  classical
  obtain ⟨K,b,hK,hb,hov⟩ := oscillator_profile_positive_overlap
  obtain ⟨B,hB,hBounds⟩ := compact_c2_bounds bulkBase bulkTheta
    bulkBase_regular.1 bulkTheta_regular.1 bulkBase_regular.2 bulkTheta_regular.2
  let C := B+3*B^2+B^3
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hC : 0 < C := by dsimp [C]; positivity
  let r (k : ℕ) := Real.sqrt (∫ x, (bulkProfile K k x)^2)
  let e (k : ℕ) := Real.sqrt (∫ x, (-deriv (deriv (bulkProfile K k)) x+
    (x^2/4-1/2)*bulkProfile K k x)^2)
  let d (k : ℕ) := Real.sqrt (∫ x, (deriv (deriv (bulkProfile K k)) x)^2)
  have supSmall (k : Fin K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |bulkProfile K k x| ≤ C := by
    obtain ⟨hc,hsup⟩ := small_profile_regular K k k.isLt
    obtain ⟨c,hc'⟩ := hsup.exists_bound_of_continuous hc.continuous
    exact ⟨max 0 c,le_max_left _ _,fun x => (by
      rw [← Real.norm_eq_abs]
      exact (hc' x).trans (le_max_right _ _))⟩
  choose v hv vBound using supSmall
  let R := 2*B + ∑ j : Fin K, r j
  let H := 4*(C+2*B) + ∑ j : Fin K, e j
  let S := 4*C + ∑ j : Fin K, d j
  let A := B + ∑ j : Fin K, v j*Real.sqrt (Real.sqrt (bulkLambda j))
  have hr₀ (j : Fin K) : 0 ≤ r j := by unfold r; positivity
  have he₀ (j : Fin K) : 0 ≤ e j := by unfold e; positivity
  have hd₀ (j : Fin K) : 0 ≤ d j := by unfold d; positivity
  have hA₀ (j : Fin K) : 0 ≤ v j*Real.sqrt (Real.sqrt (bulkLambda j)) := mul_nonneg (hv j) (by positivity)
  have sum₀ (g : Fin K → ℝ) (hg : ∀ j, 0 ≤ g j) : 0 ≤ ∑ j, g j := Finset.sum_nonneg fun j _ => hg j
  have hR : 0 < R := add_pos_of_pos_of_nonneg (by positivity) (sum₀ _ hr₀)
  have hH : 0 < H := add_pos_of_pos_of_nonneg (by positivity) (sum₀ _ he₀)
  have hS : 0 < S := add_pos_of_pos_of_nonneg (by positivity) (sum₀ _ hd₀)
  have hA : 0 < A := add_pos_of_pos_of_nonneg hB₀ (sum₀ _ hA₀)
  refine ⟨K,b,R,H,S,A,hb,hR,hH,hS,hA,?_⟩
  intro k f
  have hL : (1:ℝ) ≤ (k:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  by_cases hk : k < K
  · let j : Fin K := ⟨k,hk⟩
    obtain ⟨hc,hs⟩ := small_profile_regular K k hk
    have sup (g : Fin K → ℝ) (hg : ∀ j, 0 ≤ g j) : g j ≤ ∑ i, g i :=
      Finset.single_le_sum (fun i _ => hg i) (Finset.mem_univ _)
    have h₀ : r k ≤ R := (sup _ hr₀).trans (le_add_of_nonneg_left (by positivity))
    have h₁ : e k ≤ H := (sup _ he₀).trans (le_add_of_nonneg_left (by positivity))
    have h₂ : d k ≤ S := (sup _ hd₀).trans (le_add_of_nonneg_left (by positivity))
    have hr' : 0 < Real.sqrt (Real.sqrt (bulkLambda k)) := by unfold bulkLambda; positivity
    have h₃ : v j*Real.sqrt (Real.sqrt (bulkLambda k)) ≤ A :=
      (sup _ hA₀).trans (le_add_of_nonneg_left hB₀.le)
    refine ⟨hc,hs,?_,h₁.trans (le_mul_of_one_le_right hH.le hL),h₂.trans (le_mul_of_one_le_right hS.le hL),?_,hov k⟩
    · have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2
      unfold r at h
      rwa [Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (f x)))] at h
    · intro x
      exact (vBound j x).trans ((le_div_iff₀ hr').mpr h₃)
  · have hk₁ : 1 ≤ k := by omega
    obtain ⟨hc,hs,h₀,h₁,h₂⟩ := large_profile_l2 k hk₁ B hB hBounds
    have E : f = fun x => bulkWindow k x*bulkTrial k x := by
      funext x
      simp only [f,bulkProfile,if_neg hk]
    refine ⟨E.symm ▸ hc,E.symm ▸ hs,?_,?_,?_,?_,hov k⟩
    · rw [E]
      exact h₀.trans (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (sum₀ _ hr₀)) 2)
    · rw [E]
      exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sum₀ _ he₀)) (by positivity))
    · rw [E]
      exact h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sum₀ _ hd₀)) (by positivity))
    · rw [E]
      intro x
      exact ((raw_bulk_bounds k hk₁ B hB hBounds).2.2.1 x).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sum₀ _ hA₀)) (by positivity))

theorem solution :
    ∃ (K : ℕ) (b R H S A : ℝ), 0 < b ∧ 0 < R ∧ 0 < H ∧ 0 < S ∧ 0 < A ∧
      ∀ k : ℕ,
        let f := Section5Verified.HermiteProposal.bulkProfile K k
        ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∫ x, (f x)^2) ≤ R^2 ∧
        Real.sqrt (∫ x, (-deriv (deriv f) x+(x^2/4-1/2)*f x)^2) ≤ H*((k:ℝ)+1) ∧
        Real.sqrt (∫ x, (deriv (deriv f) x)^2) ≤ S*((k:ℝ)+1) ∧
        (∀ x, |f x| ≤ A/Real.sqrt (Real.sqrt (Section5Verified.HermiteProposal.bulkLambda k))) ∧
        b ≤ ∫ x, section5_hermite_wave k x*f x := oscillator_profile_analytic_certificate
