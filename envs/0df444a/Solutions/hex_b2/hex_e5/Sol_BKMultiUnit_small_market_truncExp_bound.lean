-- Prove2me | solution 1 for BKMultiUnit.small_market_truncExp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:49:32.679162+00:00
-- url     : https://prove2.me/submissions/fd368b45-c031-4d2a-b9c6-cdbcfff44741

import Theorems.hex_cb.hex_d8.Thm_BKMultiUnit_truncExp_beta_revenue
import Theorems.hex_19.hex_5c.Thm_BKMultiUnit_uniform_large_truncExp_bound
import Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law
import Mathlib

open BKMultiUnit MeasureTheory Set
section
open Finset Polynomial
open scoped ENNReal

private noncomputable def B (N k : ℕ) (x : ℝ) := (bernsteinPolynomial ℝ N k).eval x
private noncomputable def avg (N : ℕ) (f : ℕ → ℝ) (x : ℝ) := ∑ k ∈ range (N+1), f k*B N k x

private lemma B_exp (N k : ℕ) (x : ℝ) : B N k x = (N.choose k:ℝ)*x^k*(1-x)^(N-k) := by simp [B,bernsteinPolynomial]
private lemma B_pos (N k : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ B N k x := by
  rw [B_exp]; have := hx.1; have := sub_nonneg.mpr hx.2; positivity
private lemma avg_zero (N : ℕ) (f : ℕ → ℝ) : avg N f 0 = f 0 := by
  simp [avg,B,bernsteinPolynomial.eval_at_0]
private lemma avg_deriv (N : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (avg (N+1) f) (((N:ℝ)+1)*avg N (fun j => f (j+1)-f j) x) x := by
  have der (k : ℕ) := ((bernsteinPolynomial ℝ (N+1) k).hasDerivAt x).const_mul (f k)
  have H := HasDerivAt.fun_sum (u := range (N+1+1)) (fun k _ => der k)
  change HasDerivAt (avg (N+1) f) (∑ k ∈ range (N+1+1), f k * ((bernsteinPolynomial ℝ (N+1) k).derivative.eval x)) x at H
  convert H using 1
  unfold avg
  rw [sum_range_succ' (fun k => f k * ((bernsteinPolynomial ℝ (N+1) k).derivative.eval x))]
  have ev (i j : ℕ) : (bernsteinPolynomial ℝ i j).eval x = B i j x := rfl
  simp only [bernsteinPolynomial.derivative_succ,bernsteinPolynomial.derivative_zero,Nat.add_sub_cancel,
    Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_natCast,Polynomial.eval_sub,Nat.cast_add,Nat.cast_one,ev,Polynomial.eval_add,Polynomial.eval_one]
  have eqr (k : ℕ) :
      f (k+1)*(((N:ℝ)+1)*(B N k x - B N (k+1) x)) =
       ((N:ℝ)+1)* (f (k+1)*B N k x - f (k+1)*B N (k+1) x) := by ring
  simp_rw [eqr]
  rw [← mul_sum,sum_sub_distrib]
  have he : ∑ k ∈ range (N+1), f k*B N k x = (∑ k ∈ range (N+1), f (k+1)*B N (k+1) x)+f 0*B N 0 x := by
    have H1 := sum_range_succ' (fun k => f k*B N k x) (N+1)
    rw [sum_range_succ (f := fun k => f k*B N k x) (n := N+1),show B N (N+1) x = 0 by simp [B_exp,Nat.choose_eq_zero_of_lt],mul_zero,add_zero] at H1
    exact H1
  simp_rw [sub_mul,sum_sub_distrib]
  rw [he]
  ring

private lemma basis_monomial {N i : ℕ} (hi : i ≤ N) (x : ℝ) :
    avg N (fun k => (k.choose i:ℝ)/(N.choose i)) x = x^i := by
  have hN : (N.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  unfold avg
  have eqn (k : ℕ) (hk : k ∈ range (N+1)) :
      (k.choose i:ℝ)/(N.choose i)*B N k x = if i ≤ k then x^i * B (N-i) (k-i) x else 0 := by
    have hk' : k ≤ N := by simpa using hk
    split_ifs with h
    · rw [B_exp,B_exp,show N-i-(k-i)=N-k by omega]
      have hC := Nat.choose_mul (n := N) h
      have hc : (N.choose k:ℝ)*(k.choose i:ℝ)=(N.choose i:ℝ)*((N-i).choose (k-i):ℝ) := by exact_mod_cast hC
      have hpow : x^k=x^i*x^(k-i) := by rw [← pow_add,show i+(k-i)=k by omega]
      rw [hpow]; field_simp; linear_combination (norm := ring_nf) x^i*x^(k-i)*(1-x)^(N-k)*hc
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  rw [sum_congr rfl eqn]
  have hsplit : N+1=i+(N-i+1) := by omega
  rw [hsplit,sum_range_add]
  have hzero : (∑ k ∈ range i, if i ≤ k then x^i*B (N-i) (k-i) x else 0) = 0 :=
    sum_eq_zero fun k hk => if_neg (not_le.mpr (mem_range.mp hk))
  rw [hzero,zero_add]
  simp only [Nat.le_add_right,if_true,Nat.add_sub_cancel_left,← mul_sum]
  have H := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ (N-i))
  simpa [B,Polynomial.eval_finsetSum] using congrArg (fun y : ℝ => x^i*y) H

private noncomputable def gcoef (N t k : ℕ) : ℝ :=
  ∑ j ∈ range k, if j < t then (1:ℝ)/(N-j : ℕ) else 0

private noncomputable def pcoef (t k : ℕ) : ℝ := if k < t then 1 else 0

private lemma gdiff (N t k : ℕ) : gcoef N t (k+1)-gcoef N t k =
    if k<t then (1:ℝ)/(N-k : ℕ) else 0 := by simp [gcoef,sum_range_succ]

private lemma pderiv (n t : ℕ) (x : ℝ) :
    HasDerivAt (avg (n+t+1) (pcoef (t+1))) (-((n+t+1:ℕ):ℝ)*B (n+t) t x) x := by
  have H := avg_deriv (n+t) (pcoef (t+1)) x
  convert H using 1
  have hd (j : ℕ) : pcoef (t+1) (j+1)-pcoef (t+1) j = if j=t then -1 else 0 := by
    unfold pcoef; split_ifs <;> norm_num <;> omega
  simp only [avg,hd,ite_mul,zero_mul,sum_ite_eq',Finset.mem_range,if_pos (show t < n+t+1 by omega)]
  push_cast; ring

private lemma gderiv (n t : ℕ) {x : ℝ} (hx : x ≠ 1) :
    HasDerivAt (avg (n+t+1) (gcoef (n+t+1) (t+1))) (avg (n+t+1) (pcoef (t+1)) x/(1-x)) x := by
  let N := n+t
  have H := avg_deriv N (gcoef (N+1) (t+1)) x
  convert H using 1
  apply (div_eq_iff (sub_ne_zero.mpr hx.symm)).mpr
  change avg (N+1) (pcoef (t+1)) x = (((N:ℝ)+1)*avg N (fun j => gcoef (N+1) (t+1) (j+1)-gcoef (N+1) (t+1) j) x)*(1-x)
  simp only [avg,gdiff,pcoef]
  rw [sum_range_succ]
  have hNt : ¬ N+1<t+1 := by dsimp [N]; omega
  rw [if_neg hNt,zero_mul,add_zero,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ N := by simpa using hj
  split_ifs with h
  · simp only [one_mul,B_exp,Nat.cast_add,Nat.cast_one]
    rw [show N+1-j=N-j+1 by omega,pow_succ]
    have hc := Nat.choose_mul_succ_eq N j
    have hh : (N.choose j:ℝ)*((N:ℝ)+1) = ((N+1).choose j:ℝ)*((N-j:ℕ)+1:ℕ) := by
      exact_mod_cast (by simpa [show N+1-j = N-j+1 by omega] using hc)
    push_cast at hh ⊢
    generalize (1-x)^(N-j) = z
    field_simp
    linear_combination (norm := ring_nf) -x^j*z*hh
  · ring

private lemma p_at_one (n t : ℕ) : avg (n+t+1) (pcoef (t+1)) 1 = 0 := by
  simp [avg,B,bernsteinPolynomial.eval_at_1,pcoef,show ¬ n+t+1<t+1 by omega, mul_ite]

private lemma beta_to_bern (n t : ℕ) (q : ℝ) :
    betaDensity n (t+1) q = ((n+t+1:ℕ):ℝ)*B (n+t) t (1-q) := by
  let N := n+t+1
  let F (z : ℝ) := avg N (pcoef (t+1)) (1-z)
  let C : ℝ := (N:ℝ)*((n+t).choose t)
  have hd (z : ℝ) : HasDerivAt F (C*(z^n*(1-z)^t)) z := by
    have h := (pderiv n t (1-z)).comp z ((hasDerivAt_id z).const_sub 1)
    apply h.congr_deriv
    simp [B_exp,C,N,show n+t-t=n by omega]; ring
  have h0 : F 0 = 0 := by simpa [F,N] using p_at_one n t
  have h1 : F 1 = 1 := by simp [F,avg_zero,pcoef]
  have norm := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun z _ => hd z) ((by fun_prop : Continuous (fun z : ℝ => C*(z^n*(1-z)^t))).intervalIntegrable 0 1)
  rw [h0,h1,sub_zero,intervalIntegral.integral_const_mul] at norm
  simp only [betaDensity,Nat.add_sub_cancel,B_exp,sub_sub_cancel,show n+t-t=n by omega]
  apply (div_eq_iff ?_).mpr
  · change _ = ((N:ℝ)*(((n+t).choose t:ℝ)*(1-q)^t*q^n))*_
    dsimp only [C] at norm
    linear_combination (norm := ring_nf) -(q^n*(1-q)^t)*norm
  · intro h; rw [h,mul_zero] at norm; norm_num at norm

private lemma bern_form (n t : ℕ) (hn : 1 ≤ n) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    (revVCG n (n+(t+1)) (truncExp (1/w))).toReal =
      (n:ℝ)*avg (n+t+1) (gcoef (n+t+1) (t+1)) (1-w)/(-w*Real.log w) := by
  let N := n+t+1
  let F (z : ℝ) := avg N (pcoef (t+1)) (1-z)
  let G (z : ℝ) := avg N (gcoef N (t+1)) (1-z)
  let p := betaDensity n (t+1)
  have hdF (z : ℝ) : HasDerivAt F (p z) z := by
    have h := (pderiv n t (1-z)).comp z ((hasDerivAt_id z).const_sub 1)
    apply h.congr_deriv; rw [show p z = _ from beta_to_bern n t z]; push_cast; ring
  have hdG {z : ℝ} (hz : 0 < z) : HasDerivAt G (-F z/z) z := by
    have h := (gderiv n t (x := 1-z) (by linarith)).comp z ((hasDerivAt_id z).const_sub 1)
    apply h.congr_deriv; dsimp [F,N]; ring_nf
  have hpc : Continuous p := by change Continuous (fun x : ℝ => x^n*(1-x)^t/_); fun_prop
  have hF1 : F 1 = 1 := by simp [F,avg_zero,pcoef]
  have hG1 : G 1 = 0 := by simp [G,avg_zero,gcoef]
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w) (b := 1) (fun z _ => hdF z) (hpc.intervalIntegrable w 1)
  have hI' : (∫ z in w..1,-Real.log z*p z) = (-Real.log 1 *F 1-G 1)-(-Real.log w*F w-G w) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => -Real.log z*F z-G z)
    · intro z hz
      rw [uIcc_of_le hw.2.le] at hz
      have hpz := hw.1.trans_le hz.1
      apply (((Real.hasDerivAt_log hpz.ne').neg.mul (hdF z)).sub (hdG hpz)).congr_deriv
      simp only [Pi.neg_apply]; field_simp; ring
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul _ hpc.continuousOn
      apply ContinuousOn.neg
      apply Real.continuousOn_log.mono
      rw [uIcc_of_le hw.2.le]
      exact fun z hz => (hw.1.trans_le hz.1).ne'
  rw [truncExp_beta_revenue n (t+1) hn (by omega) w hw]
  change (n:ℝ)/w*(1-(∫ z in w..1,p z)-(∫ z in w..1,-Real.log z*p z)/Real.log w) = (n:ℝ)*G w/(-w*Real.log w)
  rw [hI,hI',hF1,hG1,Real.log_one]
  field_simp [hw.1.ne',(Real.log_neg hw.1 hw.2).ne]; ring

private noncomputable def entropyPoly (L : ℕ) (x : ℝ) :=
  x - ∑ j ∈ range L, x^(j+2)/(((j:ℝ)+1)*((j:ℝ)+2))

private lemma entropy_bound (L : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    -(1-x)*Real.log (1-x) ≤ entropyPoly L x := by
  let h (z : ℝ) := entropyPoly L z + (1-z)*Real.log (1-z)
  have hd (z : ℝ) (hz : z < 1) : HasDerivAt h (-(∑ j ∈ range L, z^(j+1)/((j:ℝ)+1))-Real.log (1-z)) z := by
    have hsum := HasDerivAt.fun_sum (u := range L) (fun j _ => (hasDerivAt_pow (j+2) z).div_const (((j:ℝ)+1)*((j:ℝ)+2)))
    have hs := (hasDerivAt_id z).const_sub 1
    have hd' := ((hasDerivAt_id z).sub hsum).add (hs.mul (hs.log (by linarith : 1-z ≠ 0)))
    apply hd'.congr_deriv
    simp only [id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
    have hterm (j : ℕ) : (((j:ℝ)+2)*z^(j+1))/(((j:ℝ)+1)*((j:ℝ)+2)) = z^(j+1)/((j:ℝ)+1) := by field_simp
    simp only [show ∀ j : ℕ, j+2-1=j+1 by omega]
    simp_rw [hterm]
    rw [show (1-z)*(-1/(1-z)) = -1 by field_simp [(show 1-z ≠ 0 by linarith)]]
    ring
  have hm : MonotoneOn h (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun z hz => (hd z (hz.2.trans_lt hx.2)).continuousAt.continuousWithinAt)
      (fun z hz => (hd z ((interior_subset hz).2.trans_lt hx.2)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' := interior_subset hz
    have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (show |z| < 1 by rw [abs_of_nonneg hz'.1]; exact hz'.2.trans_lt hx.2)
    have hle := (hsum.summable.sum_le_tsum (range L) (fun j _ => by have := hz'.1; positivity)).trans_eq hsum.tsum_eq
    rw [(hd _ (hz'.2.trans_lt hx.2)).deriv]
    linarith
  have H := hm (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
  have hz : h 0 = 0 := by simp [h,entropyPoly]
  rw [hz] at H; dsimp only [h] at H; linarith

private noncomputable def hcoef (N L k : ℕ) : ℝ := (k:ℝ)/N -
  ∑ j ∈ range L, ((k.choose (j+2):ℝ)/(N.choose (j+2)))/(((j:ℝ)+1)*((j:ℝ)+2))

private lemma hpoly (N L : ℕ) (hN : L+1 ≤ N) (x : ℝ) : avg N (hcoef N L) x = entropyPoly L x := by
  have H := basis_monomial (N := N) (i := 1) (by omega) x
  change (∑ k ∈ range (N+1), (k.choose 1:ℝ)/(N.choose 1)*B N k x) = x^1 at H
  simp only [Nat.choose_one_right,pow_one] at H
  unfold avg hcoef
  simp_rw [sub_mul,Finset.sum_mul]
  rw [sum_sub_distrib,sum_comm,show (∑ k ∈ range (N+1), (k:ℝ)/N*B N k x) = x from H]
  unfold entropyPoly
  congr 1
  apply sum_congr rfl
  intro j hj
  have hjN : j+2 ≤ N := by have := Finset.mem_range.mp hj; omega
  rw [← basis_monomial hjN x,avg,Finset.sum_div]
  apply sum_congr rfl; intro k _; ring

private lemma certificate_suffices (n t L : ℕ) (hn : 1 ≤ n) (hL : L+1 ≤ n+t+1)
    (hcert : ∀ k ≤ n+t+1, hcoef (n+t+1) L k ≤ gcoef (n+t+1) (t+1) k) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    (n:ℝ≥0∞) ≤ revVCG n (n+(t+1)) (truncExp (1/w)) := by
  let N := n+t+1
  have hx : 1-w ∈ Ico (0:ℝ) 1 := ⟨by linarith [hw.2],by linarith [hw.1]⟩
  have h := entropy_bound L hx
  rw [sub_sub_cancel,← hpoly N L hL] at h
  have hav : avg N (hcoef N L) (1-w) ≤ avg N (gcoef N (t+1)) (1-w) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcert k (by simpa using hk)) (B_pos _ _ ⟨hx.1,hx.2.le⟩)
  have hb := h.trans hav
  have hrev := bern_form n t hn hw
  have hnR : (n:ℝ) ≤ (revVCG n (n+(t+1)) (truncExp (1/w))).toReal := by
    rw [hrev,le_div_iff₀ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hw.1) (Real.log_neg hw.1 hw.2))]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)
  simpa using ENNReal.ofReal_le_of_le_toReal hnR
end

open scoped ENNReal

private lemma dens_mass (a x y : ℝ) (ha : 0 ≤ a) (h : x ≤ y) :
    (∫⁻ v in Ico x y, ENNReal.ofReal (a * Real.exp (-a*v))) =
    ENNReal.ofReal (Real.exp (-a*x) - Real.exp (-a*y)) := by
  have hc : Continuous (fun v : ℝ => a * Real.exp (-a*v)) := by fun_prop
  have hi := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (α := ℝ) (a := x) (b := y))).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun v => mul_nonneg ha (Real.exp_pos _).le),
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  congr 1
  have hd (v : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-a*z)) (a * Real.exp (-a*v)) v := by
    convert! (((hasDerivAt_id v).const_mul (-a)).exp.neg) using 1 <;> simp [mul_comm]
  simpa [sub_eq_add_neg,add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable x y)

private lemma exp_end {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (-(Real.log r / r) * r) = 1/r := by
  have h : 0 < r := by linarith
  rw [neg_mul,div_mul_cancel₀ _ h.ne',Real.exp_neg,Real.exp_log h,one_div]

private lemma prob {r : ℝ} (hr : 1 ≤ r) : IsProbabilityMeasure (truncExp r) := by
  have hp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hp.le
  constructor
  simp only [truncExp,Measure.add_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [dens_mass _ _ _ ha hp.le,exp_end hr]
  simp only [mul_zero,Real.exp_zero]
  rw [← ENNReal.ofReal_add (by have := one_div_le_one_div_of_le zero_lt_one hr; linarith) (by positivity)]
  simp

private lemma tail {r : ℝ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 ≤ p) :
    truncExp r (Ici p) = if p ≤ r then ENNReal.ofReal (Real.exp (-(Real.log r / r)*p)) else 0 := by
  have hrp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hrp.le
  simp only [truncExp,Measure.add_apply,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,smul_eq_mul]
  have hs : Ici p ∩ Ico 0 r = Ico p r := by ext x; simp; grind
  rw [hs]
  split_ifs with h
  · simp only [indicator_of_mem (show r ∈ Ici p from h),Pi.one_apply,mul_one]
    rw [dens_mass _ _ _ ha h]
    have hh : Real.exp (-(Real.log r / r)*r) ≤ Real.exp (-(Real.log r / r)*p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha))
    rw [exp_end hr] at hh ⊢
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hh) (by positivity)]
    simp
  · simp [Ico_eq_empty_of_le (le_of_not_ge h),indicator_of_notMem (show r ∉ Ici p from h)]

private lemma tcdf {r : ℝ} (hr : 1 ≤ r) (v : ℝ) :
    1 - cdfLeft (truncExp r) v = ((truncExp r) (Ici v)).toReal := by
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma vd {r : ℝ} (hr : 1 ≤ r) : IsValueDist (truncExp r) := by
  refine ⟨prob hr,?_⟩
  have h := tcdf hr 0
  rw [tail hr le_rfl,if_pos (by linarith : (0:ℝ) ≤ r)] at h
  simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at h
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  exact (ENNReal.toReal_eq_zero_iff _).mp (show cdfLeft (truncExp r) 0 = 0 by linarith) |>.resolve_right (measure_ne_top _ _)

open Classical in
private noncomputable def success {N : ℕ} (A : Set ℝ) (v : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => v i ∈ A

private lemma success_fiber {N : ℕ} (A : Set ℝ) (S : Finset (Fin N)) :
    success A ⁻¹' {S} = univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
  classical
  ext v
  simp only [mem_preimage,mem_singleton_iff,mem_univ_pi,success,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> intro h i <;> specialize h i <;> by_cases hi : i ∈ S <;> simpa [hi] using h

private lemma meas_fiber {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (S : Finset (Fin N)) :
    MeasurableSet (success A ⁻¹' {S}) := by
  rw [success_fiber]
  exact MeasurableSet.univ_pi fun i => by split <;> simp_all

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne

private lemma kth_ge_iff {N : ℕ} {k : ℕ} (hk : 0 < k) (v : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    x ≤ (kthHighest k v).toReal ↔ k ≤ (success (Ici x) v).card := by
  classical
  rw [← ENNReal.ofReal_le_iff_le_toReal (kth_finite k v),kthHighest,Finset.le_sup_iff (ENNReal.ofReal_pos.mpr hx)]
  constructor
  · rintro ⟨i,hi,hh⟩
    have hv : x ≤ v i := (ENNReal.ofReal_le_ofReal_iff'.mp hh).resolve_right hx.not_ge
    refine (Finset.mem_filter.mp hi).2.trans (Finset.card_le_card ?_)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.trans (Finset.mem_filter.mp hj).2⟩
  · intro H
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (success (Ici x) v) v
      (Finset.card_pos.mp (hk.trans_le H))
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.trans (Finset.card_le_card ?_)⟩,?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin j hj⟩
    · exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hi).2

private lemma kth_meas {N k : ℕ} (hk : 0 < k) : Measurable (fun v : Fin N → ℝ => (kthHighest k v).toReal) := by
  classical
  apply measurable_of_Ici
  intro x
  by_cases hx : 0 < x
  · have he : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x =
        ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin N) => k ≤ s.card), success (Ici x) ⁻¹' {s} := by
      ext v
      simp [kth_ge_iff hk v hx]
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber measurableSet_Ici s)
  · have : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x = univ :=
      eq_univ_iff_forall.mpr fun _ => (le_of_not_gt hx).trans ENNReal.toReal_nonneg
    rw [this]; exact MeasurableSet.univ


private lemma vcg_mono (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (fun N => revVCG m N μ) := by
  classical
  apply monotone_nat_of_le_succ
  intro N
  let i := Fin.last N
  let π (v : Fin (N+1) → ℝ) (j : Fin N) := v (i.succAbove j)
  have hπ : MeasurePreserving π (Measure.pi fun _ : Fin (N+1) => μ) (Measure.pi fun _ : Fin N => μ) :=
    (measurePreserving_snd (μ := μ) (ν := Measure.pi fun _ : Fin N => μ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) i)
  have hmeas : Measurable fun v : Fin N → ℝ => (m:ℝ≥0∞)*kthHighest (m+1) v := by
    have H := ENNReal.measurable_ofReal.comp (kth_meas (N := N) (Nat.succ_pos m))
    have H' : Measurable fun v : Fin N → ℝ => kthHighest (m+1) v := by
      simpa only [Function.comp_def,ENNReal.ofReal_toReal (kth_finite _ _)] using H
    exact measurable_const.mul H'
  rw [revVCG,revVCG,← hπ.lintegral_comp hmeas]
  apply lintegral_mono
  intro v
  apply mul_le_mul_of_nonneg_left _ zero_le
  change kthHighest (m+1) (π v) ≤ kthHighest (m+1) v
  unfold kthHighest
  apply Finset.sup_le
  intro j hj
  apply Finset.le_sup (f := fun k => ENNReal.ofReal (v k)) (b := i.succAbove j)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans ?_⟩
  apply Finset.card_le_card_of_injOn i.succAbove
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
  · exact i.succAbove_right_injective.injOn
private lemma cmono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (cdfLeft μ) :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h))

private lemma cap (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) :
    BddAbove {v : ℝ | cdfLeft μ v ≤ 1 - q} := by
  have h : ∃ x : ℝ, 1 - q < cdfLeft μ x := by
    by_contra! hh
    have hmono : Monotone (Iio : ℝ → Set ℝ) := fun _ _ => Iio_subset_Iio
    have hsup := hmono.measure_iUnion (μ := μ)
    rw [iUnion_Iio,measure_univ] at hsup
    have H : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1-q) := by
      rw [hsup]
      exact iSup_le fun x => by
        simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hh x)
    simpa using (ENNReal.ofReal_lt_one.mpr (by linarith : 1-q < 1)).not_ge H
  obtain ⟨x,hx⟩ := h
  exact ⟨x, fun v hv => le_of_not_gt fun h => hx.not_ge ((cmono μ h.le).trans hv)⟩

private lemma zeroMem {μ : Measure ℝ} (h : IsValueDist μ) {q : ℝ} (hq : q ≤ 1) :
    (0 : ℝ) ∈ {v : ℝ | cdfLeft μ v ≤ 1-q} := by
  simpa [cdfLeft,h.2] using sub_nonneg.mpr hq

private lemma qadj {μ : Measure ℝ} (hμ : IsValueDist μ) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) (v : ℝ) :
    v ≤ upperQuantile μ q ↔ q ≤ (μ (Ici v)).toReal := by
  let _ := hμ.1
  have htail : (μ (Ici v)).toReal = 1 - cdfLeft μ v := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
    rfl
  rw [htail,le_sub_comm]
  constructor
  · intro hv
    have H (x : Iio v) : cdfLeft μ x ≤ 1-q := by
      by_contra! hh
      have : upperQuantile μ q ≤ x := csSup_le ⟨0,zeroMem hμ hq.2⟩ fun y hy =>
        le_of_not_gt fun hyx => hh.not_ge ((cmono μ hyx.le).trans hy)
      exact x.2.not_ge (hv.trans this)
    have hm : Monotone (fun x : Iio v => Iio (x : ℝ)) := fun _ _ h => Iio_subset_Iio h
    have hu : (⋃ x : Iio v, Iio (x : ℝ)) = Iio v := by
      ext y; simp only [mem_iUnion,mem_Iio]
      exact ⟨fun ⟨x,hx⟩ => hx.trans x.2, fun hy => by
        obtain ⟨x,hx,hx'⟩ := exists_between hy
        exact ⟨⟨x,hx'⟩,hx⟩⟩
    apply (ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hq.2) ?_)
    rw [← hu,hm.measure_iUnion]
    exact iSup_le fun x => by
      simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (H x)
  · intro hv
    exact le_csSup (cap μ hq.1) hv

private lemma stat_ae {N m : ℕ} (hm : m < N) : ∀ᵐ q ∂orderStatLaw (m+1) N, q ∈ Ioc (0:ℝ) 1 := by
  rw [orderStatLaw,if_pos (show m+1 ≤ N from hm)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have h : ∀ᵐ q : ℝ ∂volume.restrict (Icc (0:ℝ) 1), q ≠ 0 := by apply ae_restrict_of_ae; simp [ae_iff]
  filter_upwards [h,ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with x hx hI
  exact ⟨lt_of_le_of_ne hI.1 hx.symm,hI.2⟩

private lemma lawprob {n N : ℕ} (h : n < N) : IsProbabilityMeasure (orderStatLaw (n+1) N) := by
  constructor
  let _ : IsProbabilityMeasure (truncExp 1) := prob le_rfl
  have H := order_statistic_quantile_law (by omega) h (truncExp 1) (vd le_rfl) (fun _ => 1) measurable_const
  simpa using H.symm

private lemma trivial_cap (n t : ℕ) (ht : 0 < t) : revVCG n (n+t) (truncExp 1) = n := by
  letI : IsProbabilityMeasure (orderStatLaw (n+1) (n+t)) := lawprob (by omega)
  rw [revVCG,lintegral_const_mul' _ _ (by simp)]
  have H := order_statistic_quantile_law (Nat.succ_pos n) (by omega : n+1 ≤ n+t) (truncExp 1) (vd le_rfl) ENNReal.ofReal ENNReal.measurable_ofReal
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at H
  rw [H]
  have he : (fun q => ENNReal.ofReal (upperQuantile (truncExp 1) q)) =ᵐ[orderStatLaw (n+1) (n+t)] (fun _ => 1) := by
    filter_upwards [stat_ae (by omega : n < n+t)] with q hq
    have hr : upperQuantile (truncExp 1) q = 1 := by
      apply le_antisymm
      · by_contra! hh
        have htail := (qadj (vd (r := 1) le_rfl) hq _).mp le_rfl
        rw [tail (r := 1) le_rfl (by linarith),if_neg hh.not_ge,ENNReal.toReal_zero] at htail
        exact hq.1.not_ge htail
      · apply (qadj (vd (r := 1) le_rfl) hq _).mpr
        simpa [tail (r := 1) le_rfl zero_le_one] using hq.2
    simp [hr]
  rw [lintegral_congr_ae he]; simp

private def tSmall (n : ℕ) := ⌈(43/100:ℚ)*n+(2/3:ℚ)*n.log2⌉₊
private def smallDeg (N : ℕ) := min 7 (N-1)
private def qG (N t k : ℕ) : ℚ :=
  ((List.range (min k t)).map fun j => (1:ℚ)/(N-j : ℕ)).sum
private def qH (N L k : ℕ) : ℚ := (k:ℚ)/N -
  ((List.range L).map fun j => ((Nat.fast_choose k (j+2):ℚ)/(Nat.fast_choose N (j+2)))/(((j:ℚ)+1)*((j:ℚ)+2))).sum

private def checked (n : ℕ) : Bool :=
  let t := tSmall n
  let N := n+t
  let L := smallDeg N
  ((List.range (N+1)).all fun k => decide (qH N L k ≤ qG N t k))


open Finset

private lemma list_sum_range {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private lemma real_qH (N L k : ℕ) : (qH N L k:ℝ) = hcoef N L k := by
  simp only [qH,hcoef,list_sum_range,← Nat.choose_eq_fast_choose]
  push_cast; rfl

private lemma real_qG (N t k : ℕ) : (qG N t k:ℝ) = gcoef N t k := by
  simp only [qG,list_sum_range,gcoef]
  push_cast
  rw [← sum_filter]
  congr 1
  ext j; simp [lt_min_iff]

private lemma tSmall_le (n : ℕ) (hn : 1 ≤ n) : tSmall n ≤ tn n := by
  have he : 367/1000 ≤ 1/Real.exp 1 := (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_one_lt_d9])
  have hs : 43/100 ≤ Real.exp (1/Real.exp 1)-1 := by
    nlinarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 1/Real.exp 1),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 367/1000) he 2]
  have hp : 2^n.log2 ≤ n := Nat.log2_self_le (by omega)
  have hpR : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast hp
  have hl := Real.log_le_log (by positivity) hpR
  rw [Real.log_pow] at hl
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hr := Nat.le_ceil ((Real.exp (1/Real.exp 1)-1)*(n:ℝ)+1.05*Real.log n)
  change _ ≤ (tn n:ℝ) at hr
  have H : (43/100:ℝ)*n+(2/3:ℝ)*n.log2 ≤ (tn n:ℝ) := by
    nlinarith only [hl,hln,hr,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left (show 2/3 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) n.log2)]
  apply Nat.ceil_le.mpr
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact H

private lemma from_bool (n : ℕ) (hn : 1 ≤ n) (hc : checked n = true) (r : ℝ) (hr : r ∈ Icc (1:ℝ) (Real.exp 1)) :
    (n:ℝ≥0∞) ≤ revVCG n (n+tn n) (truncExp r) := by
  let t := tSmall n
  have ht : 0 < t := Nat.ceil_pos.mpr (by
    have hh : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity)
  let N := n+t
  have hmu : IsProbabilityMeasure (truncExp r) := prob hr.1
  refine le_trans ?_ (vcg_mono n (truncExp r) (Nat.add_le_add_left (tSmall_le n hn) n))
  change (n:ℝ≥0∞) ≤ revVCG n (n+t) (truncExp r)
  rcases hr.1.eq_or_lt with h|h
  · rw [← h,trivial_cap n t ht]
  let w := 1/r
  have hw : w ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [w]; positivity,(div_lt_one (by linarith)).mpr h⟩
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hL : smallDeg N+1 ≤ n+s+1 := by
    have hh := min_le_right 7 (N-1)
    dsimp only [smallDeg,N] at *; omega
  have hcert (k : ℕ) (hk : k ≤ n+s+1) : hcoef (n+s+1) (smallDeg N) k ≤ gcoef (n+s+1) (s+1) k := by
    have hk' : k ∈ List.range (N+1) := List.mem_range.mpr (by dsimp [N]; omega)
    have H := List.all_eq_true.mp hc k hk'
    change decide (qH N (smallDeg N) k ≤ qG N t k) = true at H
    have H' := of_decide_eq_true H
    have HH : (qH N (smallDeg N) k:ℝ) ≤ (qG N t k:ℝ) := by exact_mod_cast H'
    rw [real_qH,real_qG] at HH
    simpa only [show N=n+s+1 by dsimp [N]; omega,hs] using HH
  have H := certificate_suffices n s (smallDeg N) hn hL hcert hw
  rw [hs]; simpa only [show 1/w = r by dsimp [w]; simp] using H

private theorem checked1 : checked 1 = true := by decide +kernel
private theorem checked2 : checked 2 = true := by decide +kernel
private theorem checked3 : checked 3 = true := by decide +kernel
private theorem checked4 : checked 4 = true := by decide +kernel
private theorem checked5 : checked 5 = true := by decide +kernel
private theorem checked6 : checked 6 = true := by decide +kernel
private theorem checked7 : checked 7 = true := by decide +kernel
private theorem checked8 : checked 8 = true := by decide +kernel
private theorem checked9 : checked 9 = true := by decide +kernel
private theorem checked10 : checked 10 = true := by decide +kernel
private theorem checked11 : checked 11 = true := by decide +kernel
private theorem checked12 : checked 12 = true := by decide +kernel
private theorem checked13 : checked 13 = true := by decide +kernel
private theorem checked14 : checked 14 = true := by decide +kernel
private theorem checked15 : checked 15 = true := by decide +kernel
private theorem checked16 : checked 16 = true := by decide +kernel
private theorem checked17 : checked 17 = true := by decide +kernel
private theorem checked18 : checked 18 = true := by decide +kernel
private theorem checked19 : checked 19 = true := by decide +kernel
private theorem checked20 : checked 20 = true := by decide +kernel
private theorem checked21 : checked 21 = true := by decide +kernel
private theorem checked22 : checked 22 = true := by decide +kernel
private theorem checked23 : checked 23 = true := by decide +kernel
private theorem checked24 : checked 24 = true := by decide +kernel
private theorem checked25 : checked 25 = true := by decide +kernel
private theorem checked26 : checked 26 = true := by decide +kernel
private theorem checked27 : checked 27 = true := by decide +kernel
private theorem checked28 : checked 28 = true := by decide +kernel
private theorem checked29 : checked 29 = true := by decide +kernel
private theorem checked30 : checked 30 = true := by decide +kernel
private theorem checked31 : checked 31 = true := by decide +kernel
private theorem checked32 : checked 32 = true := by decide +kernel
private theorem checked33 : checked 33 = true := by decide +kernel
private theorem checked34 : checked 34 = true := by decide +kernel
private theorem checked35 : checked 35 = true := by decide +kernel
private theorem checked36 : checked 36 = true := by decide +kernel
private theorem checked37 : checked 37 = true := by decide +kernel
private theorem checked38 : checked 38 = true := by decide +kernel
private theorem checked39 : checked 39 = true := by decide +kernel
private theorem checked40 : checked 40 = true := by decide +kernel
private theorem checked41 : checked 41 = true := by decide +kernel
private theorem checked42 : checked 42 = true := by decide +kernel
private theorem checked43 : checked 43 = true := by decide +kernel
private theorem checked44 : checked 44 = true := by decide +kernel
private theorem checked45 : checked 45 = true := by decide +kernel
private theorem checked46 : checked 46 = true := by decide +kernel
private theorem checked47 : checked 47 = true := by decide +kernel
private theorem checked48 : checked 48 = true := by decide +kernel
private theorem checked49 : checked 49 = true := by decide +kernel
private theorem checked50 : checked 50 = true := by decide +kernel
private theorem checked51 : checked 51 = true := by decide +kernel
private theorem checked52 : checked 52 = true := by decide +kernel
private theorem checked53 : checked 53 = true := by decide +kernel
private theorem checked54 : checked 54 = true := by decide +kernel
private theorem checked55 : checked 55 = true := by decide +kernel
private theorem checked56 : checked 56 = true := by decide +kernel
private theorem checked57 : checked 57 = true := by decide +kernel
private theorem checked58 : checked 58 = true := by decide +kernel
private theorem checked59 : checked 59 = true := by decide +kernel
private theorem checked60 : checked 60 = true := by decide +kernel
private theorem checked61 : checked 61 = true := by decide +kernel
private theorem checked62 : checked 62 = true := by decide +kernel
private theorem checked63 : checked 63 = true := by decide +kernel
private theorem checked64 : checked 64 = true := by decide +kernel
private theorem checked65 : checked 65 = true := by decide +kernel
private theorem checked66 : checked 66 = true := by decide +kernel
private theorem checked67 : checked 67 = true := by decide +kernel
private theorem checked68 : checked 68 = true := by decide +kernel
private theorem checked69 : checked 69 = true := by decide +kernel
private theorem checked70 : checked 70 = true := by decide +kernel
private theorem checked71 : checked 71 = true := by decide +kernel
private theorem checked72 : checked 72 = true := by decide +kernel
private theorem checked73 : checked 73 = true := by decide +kernel
private theorem checked74 : checked 74 = true := by decide +kernel
private theorem checked75 : checked 75 = true := by decide +kernel
private theorem checked76 : checked 76 = true := by decide +kernel
private theorem checked77 : checked 77 = true := by decide +kernel
private theorem checked78 : checked 78 = true := by decide +kernel
private theorem checked79 : checked 79 = true := by decide +kernel
private theorem checked80 : checked 80 = true := by decide +kernel
private theorem checked81 : checked 81 = true := by decide +kernel
private theorem checked82 : checked 82 = true := by decide +kernel
private theorem checked83 : checked 83 = true := by decide +kernel
private theorem checked84 : checked 84 = true := by decide +kernel
private theorem checked85 : checked 85 = true := by decide +kernel
private theorem checked86 : checked 86 = true := by decide +kernel
private theorem checked87 : checked 87 = true := by decide +kernel
private theorem checked88 : checked 88 = true := by decide +kernel
private theorem checked89 : checked 89 = true := by decide +kernel
private theorem checked90 : checked 90 = true := by decide +kernel
private theorem checked91 : checked 91 = true := by decide +kernel
private theorem checked92 : checked 92 = true := by decide +kernel
private theorem checked93 : checked 93 = true := by decide +kernel
private theorem checked94 : checked 94 = true := by decide +kernel
private theorem checked95 : checked 95 = true := by decide +kernel
private theorem checked96 : checked 96 = true := by decide +kernel
private theorem checked97 : checked 97 = true := by decide +kernel
private theorem checked98 : checked 98 = true := by decide +kernel
private theorem checked99 : checked 99 = true := by decide +kernel

theorem solution (n : ℕ) (hn : 1 ≤ n) (_ : n ≤ 593) (r : ℝ) (hr : r ∈ Icc (1:ℝ) (Real.exp 1)) :
    (n:ℝ≥0∞) ≤ revVCG n (n+tn n) (truncExp r) := by
  by_cases hbig : 100 ≤ n
  · exact uniform_large_truncExp_bound n hbig r hr
  apply from_bool n hn _ r hr
  have hN : n ≤ 99 := by omega
  interval_cases n
  exacts [checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked52, checked53, checked54, checked55, checked56, checked57, checked58, checked59, checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, checked73, checked74, checked75, checked76, checked77, checked78, checked79, checked80, checked81, checked82, checked83, checked84, checked85, checked86, checked87, checked88, checked89, checked90, checked91, checked92, checked93, checked94, checked95, checked96, checked97, checked98, checked99]
