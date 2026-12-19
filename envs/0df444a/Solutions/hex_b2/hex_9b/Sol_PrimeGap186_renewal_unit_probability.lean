-- Prove2me | solution 1 for PrimeGap186.renewal_unit_probability
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:01:08.771659+00:00
-- url     : https://prove2.me/submissions/0292e1de-21b7-4db3-9c80-79d06ae44d53

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_c5.hex_1a.Thm_PrimeGap186_dickman_laplace_asymptotic
import Theorems.hex_02.hex_4c.Thm_PrimeGap186_renewal_laplace_derivative
open MeasureTheory Set Real Filter PrimeGap186
open scoped Topology
namespace UnitCalc
variable {k : ℝ} {F : ℝ → ℝ}
lemma slope (hm : Monotone F)
    (hr : ∀ x : ℝ, 0 < x → x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k))
    (x : ℝ) (hx : 0 < x)
    (cg : ContinuousAt (fun y => 2 * F y - F (y-k)) x) :
    HasDerivAt F ((F x - F (x-k))/x) x := by
  let g := fun y => 2 * F y - F (y-k)
  have hm' : Monotone (fun y => F (y-k)) := fun _ _ h => hm (sub_le_sub_right h _)
  have hg : IntervalIntegrable g volume 0 x :=
    (hm.intervalIntegrable.const_mul 2).sub hm'.intervalIntegrable
  have mg : Measurable g := (measurable_const.mul hm.measurable).sub hm'.measurable
  have hd := intervalIntegral.integral_hasDerivAt_right hg
    mg.stronglyMeasurable.stronglyMeasurableAtFilter cg
  have he := hd.div (hasDerivAt_id' x) hx.ne'
  have eq : F =ᶠ[𝓝 x] fun z => (∫ y in (0:ℝ)..z, g y) / z := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    dsimp [g]
    rw [← hr z hz, mul_div_cancel_left₀ _ (ne_of_gt hz)]
  have hi : (∫ y in (0:ℝ)..x, g y) = x * F x := (hr x hx).symm
  rw [hi] at he
  have E : (F x - F (x-k))/x = (g x * x - x * F x * 1)/x^2 := by
    unfold g
    field_simp
    ring
  rw [E]
  exact he.congr_of_eventuallyEq eq

end UnitCalc
set_option maxHeartbeats 2500000 in
theorem solution (k : ℝ) (hk : 0 < k) (F : ℝ → ℝ)
    (hm : Monotone F) (hz : ∀ x, x ≤ 0 → F x = 0)
    (ht : Tendsto F atTop (𝓝 1))
    (hr : ∀ x : ℝ, 0 < x → x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k)) :
    F k = Real.exp (-Real.eulerMascheroniConstant) := by
  have hm' : Monotone (fun y => F (y-k)) := fun _ _ h => hm (sub_le_sub_right h _)
  have cp (x : ℝ) (hx : 0 < x) : ContinuousAt F x := by
    have hg : Continuous (fun z => ∫ y in (0:ℝ)..z, 2 * F y - F (y-k)) :=
      intervalIntegral.continuous_primitive
        (fun _ _ => (hm.intervalIntegrable.const_mul 2).sub hm'.intervalIntegrable) 0
    apply (hg.continuousAt.div continuousAt_id hx.ne').congr
    filter_upwards [Ioi_mem_nhds hx] with y hy
    dsimp
    rw [← hr y hy, mul_div_cancel_left₀ _ (ne_of_gt hy)]
  have hb (x : ℝ) : F x ∈ Icc (0:ℝ) 1 := by
    refine ⟨?_,ge_of_tendsto ht ((eventually_ge_atTop x).mono fun y hy => hm hy)⟩
    rcases le_total x 0 with h|h
    · exact (hz x h).ge
    · exact (hz 0 le_rfl).ge.trans (hm h)
  have first (x : ℝ) (hp : 0 < x) (h : x ≤ k) : F x / x = F k / k := by
    have cont : ContinuousOn (fun y => F y / y) (Icc x k) :=
      (show ContinuousOn F (Icc x k) from fun y hy => (cp y (hp.trans_le hy.1)).continuousWithinAt).div continuousOn_id (fun _ hy => (hp.trans_le hy.1).ne')
    have dd (y : ℝ) (hy : y ∈ Ioo x k) : HasDerivAt (fun z => F z / z) 0 y := by
      have py := hp.trans hy.1
      have der := UnitCalc.slope hm hr y py (by
        apply (continuousAt_const.mul (cp y py) |>.sub (continuousAt_const (y := (0:ℝ)))).congr
        filter_upwards [Iio_mem_nhds hy.2] with z hz'
        exact congrArg (fun w => 2 * F z - w) (hz (z-k) (sub_nonpos.mpr (le_of_lt hz'))).symm)
      have hh := der.div (hasDerivAt_id' y) py.ne'
      rw [hz _ (sub_nonpos.mpr hy.2.le), sub_zero, div_mul_cancel₀ _ py.ne',
        mul_one, sub_self, zero_div] at hh
      exact hh
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h cont
      (f' := fun _ => 0) dd (intervalIntegrable_const)
    simp only [intervalIntegral.integral_zero] at e
    linarith
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : 0 < x
    · exact cp x h
    · apply (show ContinuousAt (fun y : ℝ => max y 0 * (F k / k)) x by fun_prop).congr
      filter_upwards [Iio_mem_nhds ((le_of_not_gt h).trans_lt hk)] with y hy
      change max y 0 * (F k / k) = F y
      rcases le_or_gt y 0 with he|he
      · rw [max_eq_right he, hz y he,zero_mul]
      · rw [max_eq_left he.le,← first y he (le_of_lt hy),mul_div_cancel₀ _ he.ne']
  have hd (x : ℝ) (hx : 0 < x) := UnitCalc.slope hm hr x hx
    (show Continuous (fun y => 2 * F y - F (y-k)) from
      (continuous_const.mul hc).sub (hc.comp (continuous_id.sub continuous_const))).continuousAt
  let A := fun s t : ℝ => exp (-t) * F (k*t/s)
  let L := fun s : ℝ => ∫ t : ℝ in Ioi 0, A s t
  have ha (s : ℝ) : Continuous (A s) := by unfold A; fun_prop
  have h0 : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    rw [← integral_exp_neg_Ioi_zero]
    refine tendsto_integral_filter_of_dominated_convergence (F := A) (fun t => exp (-t))
      (Eventually.of_forall fun s => (ha s).aestronglyMeasurable) ?_ (integrableOn_exp_neg_Ioi 0) ?_
    · filter_upwards with s
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A s t from mul_nonneg (exp_pos _).le (hb _).1)]
      exact mul_le_of_le_one_right (exp_pos _).le (hb _).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hp : 0 < t := ht'
      have htend : Tendsto (fun s : ℝ => k*t/s) (𝓝[>] 0) atTop := by
        simp_rw [div_eq_mul_inv]
        exact tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hk hp)
      simpa only [A,Function.comp_def,mul_one] using (ht.comp htend).const_mul (exp (-t))
  have hi := dickman_laplace_asymptotic L h0 (renewal_laplace_derivative k hk F hc hz hb hd)
  let b := fun t : ℝ => t * exp (-t)
  have he : (∫ t in Ioi 0, b t) = 1 := by
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1+1) (r := 1) (by norm_num) (by norm_num)
    have hg := Real.Gamma_nat_eq_factorial 1
    norm_num at hg
    norm_num [b,hg] at hh ⊢
    exact hh
  have ib : IntegrableOn b (Ioi 0) := by
    by_contra h
    exact one_ne_zero (he.symm.trans (integral_undef h))
  have lin (s t : ℝ) (ht' : 0 < t) (hst : t ≤ s) : s * A s t = b t * F k := by
    have hs := ht'.trans_le hst
    have ux : 0 < k*t/s := by positivity
    have h := first _ ux ((div_le_iff₀ hs).mpr (mul_le_mul_of_nonneg_left hst hk.le))
    rw [div_eq_div_iff ux.ne' hk.ne'] at h
    have h' : s * F (k*t/s) = t * F k := by
      field_simp at h
      nlinarith
    unfold A b
    linear_combination exp (-t) * h'
  have hl : Tendsto (fun s => s * L s) atTop (𝓝 (F k)) := by
    have hh : Tendsto (fun s => ∫ t in Ioi 0, s * A s t) atTop
        (𝓝 (∫ t in Ioi 0, b t * F k)) := by
      refine tendsto_integral_filter_of_dominated_convergence (F := fun s t => s * A s t)
        b (Eventually.of_forall fun s => (continuous_const.mul (ha s)).aestronglyMeasurable) ?_ ib ?_
      · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
        have ht0 : 0 < t := ht'
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs.le
          (show 0 ≤ A s t from mul_nonneg (exp_pos _).le (hb _).1))]
        rcases le_total t s with h|h
        · rw [lin s t ht0 h]
          exact mul_le_of_le_one_right (mul_nonneg ht0.le (exp_pos _).le) (hb _).2
        · exact mul_le_mul h (mul_le_of_le_one_right (exp_pos _).le (hb _).2)
            (mul_nonneg (exp_pos _).le (hb _).1) ht0.le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop t] with s hs
        exact (lin s t ht' hs).symm
    simp only [integral_const_mul,integral_mul_const,he,one_mul] at hh
    exact hh
  exact tendsto_nhds_unique hl hi
