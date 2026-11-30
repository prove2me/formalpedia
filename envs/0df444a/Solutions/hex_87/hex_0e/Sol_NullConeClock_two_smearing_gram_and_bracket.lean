-- Prove2me | solution 1 for NullConeClock.two_smearing_gram_and_bracket
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:19:47.801399+00:00
-- url     : https://prove2.me/submissions/6210820e-0e28-4406-a98c-31c4618cfb82

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open Real intervalIntegral

-- BEGIN SOLUTION HELPERS
private noncomputable def angle (k : ℤ) (x : ℝ) := (k:ℝ)*(2*π)*x
private noncomputable def sn (k : ℤ) (x : ℝ) := sin (angle k x)
private noncomputable def cn (k : ℤ) (x : ℝ) := cos (angle k x)
private noncomputable def mean (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

private theorem freq_sin (k : ℤ) : mean (sn k) = 0 := by
  by_cases h : k = 0
  · simp [h,mean,sn,angle]
  have hω : (k:ℝ)*(2*π) ≠ 0 := mul_ne_zero (by exact_mod_cast h) (by positivity)
  unfold mean sn angle
  rw [integral_comp_mul_left Real.sin hω, integral_sin]
  simp [cos_int_mul_two_pi]

private theorem freq_cos (k : ℤ) : mean (cn k) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h,mean,cn,angle]
  have hω : (k:ℝ)*(2*π) ≠ 0 := mul_ne_zero (by exact_mod_cast h) (by positivity)
  have hs : sin ((k:ℝ)*(2*π)) = 0 := by
    convert sin_int_mul_pi (k*2) using 1 <;> push_cast <;> ring
  unfold mean cn angle
  rw [integral_comp_mul_left Real.cos hω, integral_cos]
  simp [h,hs]

private theorem angleSub (m n : ℤ) (x : ℝ) : angle (m-n) x = angle m x-angle n x := by
  unfold angle; push_cast; ring
private theorem angleAdd (m n : ℤ) (x : ℝ) : angle (m+n) x = angle m x+angle n x := by
  unfold angle; push_cast; ring

private theorem gram_fourier (m n : ℤ) :
    mean (fun x => sn m x * sn n x) = (mean (cn (m-n)) - mean (cn (m+n)))/2 ∧
    mean (fun x => cn m x * cn n x) = (mean (cn (m-n)) + mean (cn (m+n)))/2 ∧
    mean (fun x => sn m x * cn n x) = 0 := by
  have cc (k : ℤ) : Continuous (cn k) := by unfold cn angle; fun_prop
  have sc (k : ℤ) : Continuous (sn k) := by unfold sn angle; fun_prop
  have ss (x : ℝ) : sn m x * sn n x = (cn (m-n) x - cn (m+n) x)/2 := by
    simp only [sn,cn,angleSub,angleAdd]
    linarith only [Real.two_mul_sin_mul_sin (angle m x) (angle n x)]
  have co (x : ℝ) : cn m x * cn n x = (cn (m-n) x + cn (m+n) x)/2 := by
    simp only [cn,angleSub,angleAdd]
    linarith only [Real.two_mul_cos_mul_cos (angle m x) (angle n x)]
  have mixed (x : ℝ) : sn m x * cn n x = (sn (m-n) x + sn (m+n) x)/2 := by
    simp only [sn,cn,angleSub,angleAdd]
    linarith only [Real.two_mul_sin_mul_cos (angle m x) (angle n x)]
  refine ⟨?_,?_,?_⟩
  · simp only [mean,ss,integral_div,integral_sub ((cc _).intervalIntegrable ..) ((cc _).intervalIntegrable ..)]
  · simp only [mean,co,integral_div,integral_add ((cc _).intervalIntegrable ..) ((cc _).intervalIntegrable ..)]
  · unfold mean
    simp_rw [mixed]
    rw [integral_div,integral_add ((sc _).intervalIntegrable ..) ((sc _).intervalIntegrable ..)]
    change (mean (sn (m-n)) + mean (sn (m+n)))/2 = 0
    rw [freq_sin, freq_sin]; norm_num

private theorem pairing (f g h k : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k) (a b c d : ℝ) :
    mean (fun x => (a*f x+b*g x)*(c*h x+d*k x)) =
      a*c * mean (fun x => f x*h x) + a*d * mean (fun x => f x*k x) +
      b*c * mean (fun x => g x*h x) + b*d * mean (fun x => g x*k x) := by
  have e (x : ℝ) : (a*f x+b*g x)*(c*h x+d*k x) =
      a*c*(f x*h x) + a*d*(f x*k x) + b*c*(g x*h x) + b*d*(g x*k x) := by ring
  unfold mean
  simp_rw [e]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [integral_add,integral_const_mul]

private theorem expand_profiles (y : ℝ) :
    sin y ^ 2 * sin (2*y) = (1/2)*sin (2*y) + (-1/4)*sin (2*(2*y)) ∧
    sin y ^ 2 * (cos (2*y)+1/2) = (1/4)*cos (2*y) + (-1/4)*cos (2*(2*y)) := by
  constructor <;> rw [sin_sq_eq_half_sub]
  · rw [sin_two_mul (2*y)]; ring
  · rw [cos_two_mul (2*y)]; ring

theorem solution :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    (∀ x, HasDerivAt u (4*Real.pi*v x) x) ∧
    (∫ x in (0:ℝ)..1, u x ^ 2) = 5/32 ∧
    (∫ x in (0:ℝ)..1, v x ^ 2) = 1/16 ∧
    (∫ x in (0:ℝ)..1, u x * v x) = 0 ∧
    (∫ x in (0:ℝ)..1, u x) = 0 ∧ (∫ x in (0:ℝ)..1, v x) = 0 ∧
    (∫ x in (0:ℝ)..1, deriv u x * v x) = Real.pi/4 := by
  intro u v
  have he (x : ℝ) : u x = (1/2)*sn 1 x + (-1/4)*sn 2 x ∧
      v x = (1/4)*cn 1 x + (-1/4)*cn 2 x := by
    simpa [u,v,sn,cn,angle,mul_assoc] using expand_profiles (π*x)
  have hd (x : ℝ) : HasDerivAt u (4*π*v x) x := by
    have d (k : ℤ) : HasDerivAt (sn k) (cn k x * ((k:ℝ)*(2*π))) x := by
      change HasDerivAt (fun y : ℝ => sin ((k:ℝ)*(2*π)*y)) _ x
      simpa [cn,angle] using ((hasDerivAt_id x).const_mul ((k:ℝ)*(2*π))).sin
    rw [show u = (fun y => (1/2)*sn 1 y + (-1/4)*sn 2 y) from funext (fun y => (he y).1)]
    apply (((d 1).const_mul (1/2)).add ((d 2).const_mul (-1/4))).congr_deriv
    rw [(he x).2]; push_cast; ring
  have sc (k : ℤ) : Continuous (sn k) := by unfold sn angle; fun_prop
  have cc (k : ℤ) : Continuous (cn k) := by unfold cn angle; fun_prop
  have hu : mean (fun x => u x^2) = 5/32 := by
    simp_rw [pow_two,(fun x => (he x).1)]
    rw [pairing _ _ _ _ (sc 1) (sc 2) (sc 1) (sc 2)]
    norm_num [fun m n => (gram_fourier m n).1,freq_cos]
  have hv : mean (fun x => v x^2) = 1/16 := by
    simp_rw [pow_two,(fun x => (he x).2)]
    rw [pairing _ _ _ _ (cc 1) (cc 2) (cc 1) (cc 2)]
    norm_num [fun m n => (gram_fourier m n).2.1,freq_cos]
  have huv : mean (fun x => u x*v x) = 0 := by
    simp_rw [(fun x => (he x).1),(fun x => (he x).2)]
    rw [pairing _ _ _ _ (sc 1) (sc 2) (cc 1) (cc 2)]
    norm_num [fun m n => (gram_fourier m n).2.2]
  have linear (a b : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      mean (fun x => a*f x + b*g x) = a*mean f + b*mean g := by
    unfold mean
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [integral_add,integral_const_mul]
  have hmu : mean u = 0 := by
    rw [show u = _ from funext (fun x => (he x).1),linear _ _ _ _ (sc 1) (sc 2)]
    simp [freq_sin]
  have hmv : mean v = 0 := by
    rw [show v = _ from funext (fun x => (he x).2),linear _ _ _ _ (cc 1) (cc 2)]
    norm_num [freq_cos]
  refine ⟨hd,hu,hv,huv,hmu,hmv,?_⟩
  have e (x : ℝ) : deriv u x * v x = (4*π)*(v x^2) := by rw [(hd x).deriv]; ring
  simp_rw [e]
  rw [integral_const_mul,show (∫ x in (0:ℝ)..1, v x ^ 2) = 1/16 from hv]
  ring
