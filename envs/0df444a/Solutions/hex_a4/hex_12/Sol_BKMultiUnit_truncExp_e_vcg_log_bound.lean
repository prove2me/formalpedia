-- Prove2me | solution 1 for BKMultiUnit.truncExp_e_vcg_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:05:16.667509+00:00
-- url     : https://prove2.me/submissions/2c7117bc-3761-42e6-a436-0b1acd3d487c

import Theorems.hex_98.hex_c2.Thm_BKMultiUnit_lemma_4_4
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp

open BKMultiUnit MeasureTheory Set ProbabilityTheory
open scoped ENNReal Nat

private lemma ipow (i j : ℕ) :
    (∫ x : ℝ in Icc 0 1, x^i * (1-x)^j) = (i.factorial : ℝ) * (j.factorial : ℝ) / ((i+j+1)! : ℝ) := by
  have h := beta_eq_betaIntegralReal (i+1) (j+1) (by positivity) (by positivity)
  rw [beta,Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,
    show (i:ℝ)+1+(j+1) = (↑(i+j+1):ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  rw [h,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  push_cast
  simp only [add_sub_cancel_right,Complex.cpow_natCast]
  rw [← RCLike.re_to_complex,← integral_re]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    norm_cast
  · exact ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ)^i * (1-x)^j))).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self

private lemma moments (i j : ℕ) :
    let m := i+1
    let N := i+j+1
    let c : ℝ := N * ((N-1).choose (m-1) : ℝ)
    (∫ x : ℝ in Icc 0 1, c * (x^i*(1-x)^j)) = 1 ∧
    (∫ x : ℝ in Icc 0 1, c * (x^(i+1)*(1-x)^j)) = (m : ℝ)/(N+1) := by
  dsimp only
  rw [integral_const_mul,integral_const_mul,ipow,ipow]
  simp only [Nat.add_sub_cancel]
  have hh : ((i+j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = ((i+j)! : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j) : (i+j).choose i * i.factorial * j.factorial = (i+j).factorial)
  have he : i+1+j+1 = (i+j+1)+1 := by omega
  rw [he]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp <;> linear_combination (norm := ring_nf) hh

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

private lemma tail_cdf (p : ℝ) :
    1 - cdfLeft (truncExp (Real.exp 1)) p = ((truncExp (Real.exp 1)) (Ici p)).toReal := by
  let μ := truncExp (Real.exp 1)
  let _ : IsProbabilityMeasure μ := prob (Real.one_le_exp zero_le_one)
  change 1 - cdfLeft μ p = (μ (Ici p)).toReal
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma valexp : IsValueDist (truncExp (Real.exp 1)) := by
  refine ⟨prob (Real.one_le_exp zero_le_one),?_⟩
  have h := tail_cdf 0
  rw [tail (Real.one_le_exp zero_le_one) le_rfl,if_pos (Real.exp_pos _).le] at h
  simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at h
  let _ : IsProbabilityMeasure (truncExp (Real.exp 1)) := prob (Real.one_le_exp zero_le_one)
  exact (ENNReal.toReal_eq_zero_iff _).mp (show cdfLeft (truncExp (Real.exp 1)) 0 = 0 by linarith) |>.resolve_right (measure_ne_top _ _)

private lemma quantile_bound {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    upperQuantile (truncExp (Real.exp 1)) q ≤ -Real.exp 1 * Real.log q := by
  have he := Real.exp_pos 1
  have hl := Real.log_nonpos hq.1.le hq.2
  apply csSup_le
  · exact ⟨0,by simpa [cdfLeft,valexp.2] using sub_nonneg.mpr hq.2⟩
  intro p hp
  by_cases hp0 : 0 ≤ p
  · have H : q ≤ ((truncExp (Real.exp 1)) (Ici p)).toReal := by
      rw [← tail_cdf]
      change cdfLeft _ p ≤ 1-q at hp
      linarith
    rw [tail (Real.one_le_exp zero_le_one) hp0] at H
    split_ifs at H with h
    · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp] at H
      have H' := Real.log_le_log hq.1 H
      rw [Real.log_exp] at H'
      field_simp at H'
      linarith
    · simp at H
      exact False.elim (hq.1.not_ge H)
  · exact (le_of_not_ge hp0).trans (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he.le) hl)

private lemma line_bound {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    -q * Real.log q ≤ u + (-Real.log u-1)*q := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hq)
  rw [Real.log_div hu.ne' hq.ne'] at h
  have H := mul_le_mul_of_nonneg_right h hq.le
  simp only [sub_mul,div_mul_cancel₀ _ hq.ne',one_mul] at H
  linarith

private lemma avg_bound (i j : ℕ) :
    let n := i+1
    let N := i+j+1
    let u : ℝ := n/(N+1)
    (∫⁻ q, revenueCurve (truncExp (Real.exp 1)) q ∂orderStatLaw n N) ≤
      ENNReal.ofReal (-Real.exp 1 * u * Real.log u) := by
  dsimp only
  let n := i+1
  let N := i+j+1
  let u : ℝ := (n:ℝ)/((N:ℝ)+1)
  let C : ℝ := (N:ℝ)*((N-1).choose (n-1):ℝ)
  let d (x : ℝ) := C * (x^i*(1-x)^j)
  let line (q : ℝ) := Real.exp 1 * (u+(-Real.log u-1)*q)
  have hu : 0 < u := by dsimp [u,n,N]; positivity
  have Hd (x : ℝ) : orderStatDensity n N x = d x := by
    simp [orderStatDensity,d,C,n,N,show i+j+1-(i+1)=j by omega]; ring
  have hc : Continuous d := by dsimp [d]; fun_prop
  have hL : Continuous line := by dsimp [line]; fun_prop
  have hnn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ d x := by
    have h1 := hx.1
    have h2 := sub_nonneg.mpr hx.2
    dsimp [d,C]; positivity
  have ha : ∀ᵐ x : ℝ ∂volume.restrict (Icc 0 1), x ∈ Ioc (0:ℝ) 1 := by
    have nz : ∀ᵐ x : ℝ ∂volume.restrict (Icc (0:ℝ) 1), x ≠ 0 := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1)), nz] with x hx hne
    exact ⟨lt_of_le_of_ne hx.1 hne.symm,hx.2⟩
  have lpos {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) : 0 ≤ line x := by
    apply mul_nonneg (Real.exp_pos _).le
    exact (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx.1.le) (Real.log_nonpos hx.1.le hx.2)).trans (line_bound hx.1 hu)
  have hR {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
      revenueCurve (truncExp (Real.exp 1)) x ≤ ENNReal.ofReal (line x) := by
    rw [revenueCurve,if_pos (show 0 < x ∧ x ≤ 1 from hx)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ x*(-Real.exp 1*Real.log x) := mul_le_mul_of_nonneg_left (quantile_bound hx) hx.1.le
      _ = Real.exp 1 * (-x * Real.log x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (line_bound hx.1 hu) (Real.exp_pos _).le
  have ints (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (Icc (0:ℝ) 1) volume :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have intEq : (∫ x in Icc 0 1, d x * line x) = -Real.exp 1 * u * Real.log u := by
    obtain ⟨h0,h1⟩ := moments i j
    change ∫ x in Icc 0 1, d x = 1 at h0
    change ∫ x in Icc 0 1, C*(x^(i+1)*(1-x)^j) = u at h1
    have eqf (x : ℝ) : d x * line x = (Real.exp 1*u)*d x +
        (Real.exp 1*(-Real.log u-1))*(C*(x^(i+1)*(1-x)^j)) := by
      dsimp [d,line]; ring
    simp_rw [eqf]
    rw [integral_add (ints (fun x => (Real.exp 1*u)*d x) (continuous_const.mul hc)) (ints (fun x : ℝ => (Real.exp 1*(-Real.log u-1))*(C*(x^(i+1)*(1-x)^j))) (by fun_prop)),
      integral_const_mul (Real.exp 1*u),h0,integral_const_mul (Real.exp 1*(-Real.log u-1)),h1]
    ring
  change (∫⁻ q, _ ∂orderStatLaw n N) ≤ ENNReal.ofReal (-Real.exp 1*u*Real.log u)
  rw [orderStatLaw,if_pos (show n ≤ N by dsimp [n,N]; omega)]
  simp_rw [Hd]
  refine (lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _).trans ?_
  rw [← intEq,ofReal_integral_eq_lintegral_ofReal (ints (fun x => d x * line x) (hc.mul hL))
    (ha.mono fun x hx => mul_nonneg (hnn ⟨hx.1.le,hx.2⟩) (lpos hx))]
  apply lintegral_mono_ae
  filter_upwards [ha] with x hx
  rw [ENNReal.ofReal_mul (hnn ⟨hx.1.le,hx.2⟩)]
  exact mul_le_mul_right (hR hx) _

theorem solution (n k : ℕ) (hn : 1 ≤ n) :
    revVCG n (n+k) (truncExp (Real.exp 1)) ≤
      ENNReal.ofReal (Real.exp 1 * n * Real.log (((n+k : ℕ) : ℝ) / n)) := by
  cases k with
  | zero =>
    have hk (v : Fin n → ℝ) : kthHighest (n+1) v = 0 := by
      have hb (i : Fin n) : (Finset.univ.filter (fun j => v i ≤ v j)).card ≤ n := by
        simpa using Finset.card_le_card (Finset.filter_subset (fun j => v i ≤ v j) Finset.univ)
      simp [kthHighest,fun i => (hb i).not_gt]
    simp [revVCG,hk]
  | succ j =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let M := i.succ+j.succ
    have hMN : M-1 = i+j+1 := by dsimp [M]; omega
    have hrev := (lemma_4_4 _ valexp i.succ M (by omega)).1 (Or.inl (by dsimp [M]; omega))
    rw [hrev,hMN]
    have H := mul_le_mul_right (avg_bound i j) (M : ℝ≥0∞)
    refine H.trans_eq ?_
    rw [← ENNReal.ofReal_natCast M,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hm : ((i+j+1:ℕ):ℝ)+1 = M := by dsimp [M]; push_cast; ring
    rw [hm,Real.log_div,Real.log_div] <;> try positivity
    push_cast
    dsimp [M]
    push_cast
    field_simp
    ring
