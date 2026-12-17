-- Prove2me | solution 1 for BKMultiUnit.lemma_E_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:28:55.944194+00:00
-- url     : https://prove2.me/submissions/7091dfbd-13ee-4762-a60c-bb16458164c4

import Theorems.hex_51.hex_20.Thm_BKMultiUnit_order_statistic_quantile_law
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn
open BKMultiUnit MeasureTheory Set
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

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne



private lemma lawprob {n N : ℕ} (h : n < N) : IsProbabilityMeasure (orderStatLaw (n+1) N) := by
  constructor
  let _ : IsProbabilityMeasure (truncExp 1) := prob le_rfl
  have H := order_statistic_quantile_law (by omega) h (truncExp 1) (vd le_rfl) (fun _ => 1) measurable_const
  simpa using H.symm

private lemma density_step (n j : ℕ) (hj : n+j+2 ≤ 4*(j+1)) {x w : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hw : w ≤ x) :
    orderStatDensity (n+1) (n+j+2) x ≤ 4*(1-w)*orderStatDensity (n+1) (n+j+1) x := by
  have hc := Nat.choose_mul_succ_eq (n+j) n
  rw [show n+j+1-n=j+1 by omega] at hc
  have hcoef : (n+j+2) * (n+j+1).choose n ≤ 4 * ((n+j+1) * (n+j).choose n) := by
    calc
      _ ≤ 4*(j+1)*(n+j+1).choose n := Nat.mul_le_mul_right _ hj
      _ = _ := by rw [mul_assoc,mul_comm (j+1),← hc]; ac_rfl
  have H : ((n:ℝ)+j+2)*((n+j+1).choose n:ℝ) ≤ 4 * (((n:ℝ)+j+1)*((n+j).choose n:ℝ)) := by exact_mod_cast hcoef
  have h0 := hx.1
  have h1 := sub_nonneg.mpr hx.2
  have h' := mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ x^n * (1-x)^j*(1-x))
  have h'' := mul_le_mul_of_nonneg_left (sub_le_sub_left hw 1) (by positivity : 0 ≤ 4*(((n:ℝ)+j+1)*((n+j).choose n:ℝ))*(x^n*(1-x)^j))
  simp only [orderStatDensity,show n+j+2-1=n+j+1 by omega,Nat.add_sub_cancel,
    show n+j+2-(n+1)=j+1 by omega,show n+j+1-(n+1)=j by omega,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ (1-x) j]
  linarith only [h',h'']

private lemma tail_step (n j : ℕ) (hj : n+j+2 ≤ 4*(j+1)) {w : ℝ} (hw : w ≤ 1) :
    orderStatLaw (n+1) (n+j+2) (Ioi w) ≤ ENNReal.ofReal (4*(1-w)) * orderStatLaw (n+1) (n+j+1) (Ioi w) := by
  simp only [orderStatLaw,if_pos (show n+1 ≤ n+j+2 by omega),if_pos (show n+1 ≤ n+j+1 by omega),withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_Ioi.inter measurableSet_Icc) fun x hx => ?_
  rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 4*(1-w))]
  exact ENNReal.ofReal_le_ofReal (density_step n j hj hx.2 hx.1.le)

private lemma many_tail (n j l : ℕ) (hN : n+j+1+l ≤ 4*(j+1)) {w : ℝ} (hw : w ≤ 1) :
    orderStatLaw (n+1) (n+j+1+l) (Ioi w) ≤ (ENNReal.ofReal (4*(1-w)))^l := by
  induction l with
  | zero =>
    letI : IsProbabilityMeasure (orderStatLaw (n+1) (n+j+1)) := lawprob (by omega)
    simpa using (prob_le_one (μ := orderStatLaw (n+1) (n+j+1)) (s := Ioi w))
  | succ l ih =>
    have hs := tail_step n (j+l) (by omega) hw
    rw [show n+(j+l)+2=n+j+1+(l+1) by omega,show n+(j+l)+1=n+j+1+l by omega] at hs
    rw [pow_succ']
    exact hs.trans (mul_le_mul_of_nonneg_left (ih (by omega)) zero_le)

private lemma large_t (n : ℕ) (hn : 594 ≤ n) : n+tn n ≤ 4*(tn n-8) ∧ 8 < tn n := by
  have hcast : (594:ℝ) ≤ n := by exact_mod_cast hn
  have he : (9:ℝ)/25 ≤ 1/Real.exp 1 := (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.exp_one_lt_d9])
  have he' : (9:ℝ)/25 ≤ Real.exp (1/Real.exp 1)-1 := by linarith [Real.add_one_le_exp (1/Real.exp 1)]
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have H := Nat.le_ceil ((Real.exp (1/Real.exp 1)-1)*(n:ℝ)+1.05*Real.log n)
  change _ ≤ (tn n:ℝ) at H
  have hc : (n:ℝ)+32 ≤ 3*(tn n:ℝ) := by nlinarith only [H,hl,mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg n),hcast]
  have hh : n+32 ≤ 3*tn n := by exact_mod_cast hc
  omega

private lemma cap_mass {n t : ℕ} (ht : 8 < t) (hn : n+t ≤ 4*(t-8)) {w : ℝ} (hw : w ∈ Icc (4/5:ℝ) 1) :
    ENNReal.ofReal w ≤ orderStatLaw (n+1) (n+t) (Iic w) := by
  let ν := orderStatLaw (n+1) (n+t)
  letI : IsProbabilityMeasure ν := lawprob (by omega)
  have h := many_tail n (t-9) 8 (by omega) hw.2
  rw [show n+(t-9)+1+8=n+t by omega,← ENNReal.ofReal_pow (by linarith [hw.2] : 0 ≤ 4*(1-w))] at h
  have hx := sub_nonneg.mpr hw.2
  have hp := pow_le_pow_left₀ hx (show 1-w ≤ 1/5 by linarith [hw.1]) 7
  have hp' : (4*(1-w))^8 ≤ 1-w := by
    rw [mul_pow,pow_succ (1-w) 7]
    nlinarith only [mul_le_mul_of_nonneg_right hp hx,hx]
  have he : ν (Ioi w) ≤ ENNReal.ofReal (1-w) := h.trans (ENNReal.ofReal_le_ofReal hp')
  change _ ≤ ν _
  rw [← compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi]
  have hh : ENNReal.ofReal w + ENNReal.ofReal (1-w) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith [hw.1]) hx]; simp
  have h' := (add_le_add_right he (ENNReal.ofReal w)).trans_eq hh
  exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) h'

private lemma vcg_cap {n t : ℕ} (ht : 0 < t) {r : ℝ} (hr : 1 ≤ r) :
    (n:ℝ≥0∞) * (ENNReal.ofReal r * orderStatLaw (n+1) (n+t) (Iic (1/r))) ≤ revVCG n (n+t) (truncExp r) := by
  have hp : 0 < r := by linarith
  rw [revVCG,lintegral_const_mul' _ _ (by simp)]
  have H := order_statistic_quantile_law (Nat.succ_pos n) (by omega : n+1 ≤ n+t) (truncExp r) (vd hr) ENNReal.ofReal ENNReal.measurable_ofReal
  simp only [ENNReal.ofReal_toReal (kth_finite _ _)] at H
  rw [H,← setLIntegral_const,← lintegral_indicator measurableSet_Iic]
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply lintegral_mono_ae
  filter_upwards [stat_ae (by omega : n < n+t)] with q hq
  by_cases hqw : q ≤ 1/r
  · rw [indicator_of_mem (show q ∈ Iic (1/r) from hqw)]
    apply ENNReal.ofReal_le_ofReal
    apply (qadj (vd hr) hq r).mpr
    rwa [tail hr hp.le,if_pos le_rfl,exp_end hr,ENNReal.toReal_ofReal (one_div_pos.mpr hp).le]
  · rw [indicator_of_notMem (show q ∉ Iic (1/r) from hqw)]; exact zero_le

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

theorem solution (n : ℕ) (hn : 594 ≤ n) (r : ℝ) (hr : r ∈ Icc (1:ℝ) (5/4)) :
    revVCG n (n+tn n) (truncExp 1) ≤ revVCG n (n+tn n) (truncExp r) ∧
    revVCG n (n+tn n) (truncExp 1) = n := by
  obtain ⟨hs,ht⟩ := large_t n hn
  have hp : 0 < r := by linarith [hr.1]
  have H := cap_mass ht hs (w := 1/r) ⟨(le_div_iff₀ hp).mpr (by linarith [hr.2]),(div_le_one hp).mpr hr.1⟩
  have h := vcg_cap (n := n) (t := tn n) (by omega) hr.1
  have h' := mul_le_mul_of_nonneg_left H (zero_le (a := ENNReal.ofReal r))
  rw [← ENNReal.ofReal_mul hp.le, mul_one_div_cancel hp.ne',ENNReal.ofReal_one] at h'
  rw [trivial_cap n _ (by omega)]
  refine ⟨le_trans ?_ h,rfl⟩
  simpa using mul_le_mul_of_nonneg_left h' (zero_le (a := (n:ℝ≥0∞)))
