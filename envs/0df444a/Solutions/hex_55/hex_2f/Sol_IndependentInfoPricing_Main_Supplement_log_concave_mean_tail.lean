-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.log_concave_mean_tail
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:53.470752+00:00
-- url     : https://prove2.me/submissions/0d5bc139-0c12-4e49-a7f8-95ebfc995423

import Definitions.hex_ad.hex_cd.Def_IndependentInfoPricing_Main_Supplement_LogConcave

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement

private lemma shift_tail (f : ℝ → ℝ) (x : ℝ) :
    (∫ u in Set.Ioi 0, f (x + u)) = ∫ u in Set.Ioi x, f u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self ((Set.Ioi x).indicator f) x]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by simp [Set.indicator]

private lemma four_point (f : ℝ → ℝ) (hl : ConvexOptimization.LogConcaveOn Set.univ f)
    {x y u : ℝ} (hxy : x ≤ y) (hu : 0 ≤ u) : f x * f (y+u) ≤ f (x+u) * f y := by
  have hf (z : ℝ) := hl.1 z (Set.mem_univ _)
  rcases hxy.eq_or_lt with he | ht
  · rw [he, mul_comm]
  have hd : 0 < y+u-x := by linarith
  let a := (y-x)/(y+u-x)
  let b := u/(y+u-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy) hd.le
  have hb : 0 ≤ b := div_nonneg hu hd.le
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have hx := hl.2 x (Set.mem_univ _) (y+u) (Set.mem_univ _) a b ha hb hab
  have hy := hl.2 x (Set.mem_univ _) (y+u) (Set.mem_univ _) b a hb ha (by linarith)
  rw [smul_eq_mul, smul_eq_mul, show a*x+b*(y+u)=x+u by unfold a b; field_simp; ring] at hx
  rw [smul_eq_mul, smul_eq_mul, show b*x+a*(y+u)=y by unfold a b; field_simp; ring] at hy
  rcases (hf x).eq_or_lt with h | h
  · rw [← h,zero_mul]; exact mul_nonneg (hf _) (hf _)
  rcases (hf (y+u)).eq_or_lt with h' | h'
  · rw [← h',mul_zero]; exact mul_nonneg (hf _) (hf _)
  calc
    _ = (f x ^ a * f (y+u)^b) * (f x^b * f (y+u)^a) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add h, ← Real.rpow_add h', add_comm b a, hab,
        Real.rpow_one, Real.rpow_one]
    _ ≤ _ := mul_le_mul hx hy (by positivity) (hf _)

private lemma tail_order (f : ℝ → ℝ) (hl : ConvexOptimization.LogConcaveOn Set.univ f)
    (hi : Integrable f) {x y : ℝ} (hxy : x ≤ y) :
    f x * (∫ v in Set.Ioi y, f v) ≤ f y * (∫ v in Set.Ioi x, f v) := by
  rw [← shift_tail, ← shift_tail f x, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ((hi.comp_add_left y).const_mul _).integrableOn
    ((hi.comp_add_left x).const_mul _).integrableOn measurableSet_Ioi ?_
  intro u hu
  rw [mul_comm (f y)]
  exact four_point f hl hxy (le_of_lt hu)

private lemma mean_interior (W : Measure ℝ) [IsProbabilityMeasure W] [NullSingletonClass W]
    (f : ℝ → ℝ) (hf : ∀ᵐ x ∂W, 0 < f x) (hl : ConvexOptimization.LogConcaveOn Set.univ f)
    (hint : Integrable (fun x => x) W) (m : ℝ) (he : m = ∫ x, x ∂W) :
    0 < f m ∧ 0 < W.real (Set.Ici m) := by
  have not_eq : ¬ (∀ᵐ x ∂W, x = m) := by
    intro h
    have hn : ∀ᵐ x ∂W, x ∉ ({m} : Set ℝ) := measure_eq_zero_iff_ae_notMem.mp (measure_singleton m)
    obtain ⟨x,hx,hx'⟩ := (h.and hn).exists
    exact hx' hx
  have hn : ¬ (∀ᵐ x ∂W, m ≤ x) := by
    intro h
    have hzero : ∫ x, x - m ∂W = 0 := by rw [integral_sub hint (integrable_const _)] ; simp [← he]
    have hz := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun x hx => sub_nonneg.mpr hx)
      (hint.sub (integrable_const m))).mp hzero
    exact not_eq (hz.mono fun x hx => sub_eq_zero.mp hx)
  have hp : ¬ (∀ᵐ x ∂W, x ≤ m) := by
    intro h
    have hzero : ∫ x, m - x ∂W = 0 := by rw [integral_sub (integrable_const _) hint]; simp [← he]
    have hz := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun x hx => sub_nonneg.mpr hx)
      ((integrable_const m).sub hint)).mp hzero
    exact not_eq (hz.mono fun x hx => (sub_eq_zero.mp hx).symm)
  have low : ∃ x < m, 0 < f x := by
    by_contra! h
    exact hn (hf.mono fun x hx => le_of_not_gt fun hlt => hx.not_ge (h x hlt))
  have high : ∃ y > m, 0 < f y := by
    by_contra! h
    exact hp (hf.mono fun x hx => le_of_not_gt fun hlt => hx.not_ge (h x hlt))
  obtain ⟨x,hx,hfx⟩ := low
  obtain ⟨y,hy,hfy⟩ := high
  have hd : 0 < y-x := by linarith
  constructor
  · have h := hl.2 x (Set.mem_univ _) y (Set.mem_univ _) ((y-m)/(y-x)) ((m-x)/(y-x))
      (by exact div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le)
      (by field_simp; ring)
    rw [smul_eq_mul,smul_eq_mul, show (y-m)/(y-x)*x+(m-x)/(y-x)*y=m by field_simp; ring] at h
    exact lt_of_lt_of_le (by positivity) h
  · refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro hz
    exact hp ((measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx => (lt_of_not_ge hx).le)

private lemma tail_primitive (f : ℝ → ℝ) (hi : Integrable f) :
    Continuous (fun x => ∫ t in Set.Ioi x, f t) ∧ ∀ a b : ℝ, a ≤ b →
      (∫ t in Set.Ioi a, f t) = (∫ t in a..b, f t) + ∫ t in Set.Ioi b, f t := by
  have diff (a b : ℝ) (hab : a ≤ b) : (∫ t in Set.Ioi a, f t) = (∫ t in a..b, f t) +
      ∫ t in Set.Ioi b, f t := by
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_union _ measurableSet_Ioi
      hi.integrableOn hi.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hab]
    exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy
  refine ⟨?_, diff⟩
  have h : (fun x => ∫ t in Set.Ioi x, f t) = fun x =>
      (∫ t in Set.Ioi 0, f t) - ∫ t in (0:ℝ)..x, f t := by
    funext x
    rcases le_total 0 x with he | he
    · linarith [diff 0 x he]
    · rw [intervalIntegral.integral_symm]; linarith [diff x 0 he]
  rw [h]
  exact continuous_const.sub (intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) _)

private lemma tail_estimate (f : ℝ → ℝ) (hi : Integrable f)
    (hl : ConvexOptimization.LogConcaveOn Set.univ f) (m : ℝ) (hf : 0 < f m)
    (S : ℝ → ℝ) (hs : ∀ x, S x = ∫ t in Set.Ioi x, f t) (hp : 0 < S m) :
    ∃ b : ℝ, b < m ∧ (∫ x in Set.Ioi b, S x) ≤ Real.exp 1 * S m * (m-b) := by
  let h := f m / S m
  have hh : 0 < h := div_pos hf hp
  let b := m - h⁻¹
  have hb : b < m := sub_lt_self m (by positivity)
  have hbm : h * (m-b) = 1 := by unfold b; field_simp; ring
  have hS : Continuous S := by rw [funext hs]; exact (tail_primitive f hi).1
  have hnn (x : ℝ) : 0 ≤ S x := by rw [hs]; exact integral_nonneg fun y => hl.1 y (Set.mem_univ _)
  have left (x : ℝ) (hx : x ≤ m) : f x ≤ h * S x := by
    unfold h
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, hs, hs]
    exact tail_order f hl hi hx
  have right (x : ℝ) (hx : m ≤ x) : S x ≤ f x / h := by
    rw [le_div_iff₀ hh]
    unfold h
    rw [← mul_div_assoc, div_le_iff₀ hp, hs, hs, mul_comm _ (f m)]
    exact tail_order f hl hi hx
  have hright : IntegrableOn S (Set.Ioi m) := by
    apply (hi.div_const h).integrableOn.mono' hS.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact right x (le_of_lt hx)
  have htail : (∫ t in Set.Ioi m, S t) ≤ S m / h := by
    rw [hs m, ← integral_div]
    exact setIntegral_mono_on hright (hi.div_const h).integrableOn measurableSet_Ioi
      (fun x hx => right x (le_of_lt hx))
  let H (x : ℝ) := S m + h * ∫ u in x..m, S u
  have hH (x : ℝ) (hx : x ≤ m) : S x ≤ H x := by
    have hi' := intervalIntegral.integral_mono_on hx (hi.intervalIntegrable (a:=x) (b:=m))
      ((show Continuous (fun t => h*S t) from continuous_const.mul hS).intervalIntegrable x m (μ := volume))
      (fun u hu => left u hu.2)
    rw [intervalIntegral.integral_const_mul] at hi'
    have hx' := (tail_primitive f hi).2 x m hx
    rw [← hs x, ← hs m] at hx'
    unfold H
    linarith
  have hder (x : ℝ) : HasDerivAt H (h * (-S x)) x := by
    exact ((intervalIntegral.integral_hasDerivAt_left (hS.intervalIntegrable x m)
      hS.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt).const_mul h).const_add _
  let G (x : ℝ) := H x * Real.exp (h*x)
  let G' (x : ℝ) := h * (-S x) * Real.exp (h*x) + H x * (Real.exp (h*x) * (h*1))
  have hg (x : ℝ) : HasDerivAt G (G' x) x :=
    (hder x).mul (((hasDerivAt_id' x).const_mul h).exp)
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hmono : MonotoneOn G (Set.Iic m) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _) hc.continuousOn
      (fun x _ => (hg x).hasDerivWithinAt) (fun x hx => ?_)
    have hx' : x ≤ m := Set.mem_Iic.mp (interior_subset hx)
    unfold G'
    nlinarith only [mul_nonneg (mul_nonneg hh.le (Real.exp_pos (h*x)).le)
      (sub_nonneg.mpr (hH x hx'))]
  have hb' : H b ≤ Real.exp 1 * S m := by
    have he := hmono (Set.mem_Iic.mpr hb.le) Set.self_mem_Iic hb.le
    have heq : h*m = h*b + 1 := by linarith
    have hm : H m = S m := by simp [H]
    unfold G at he
    rw [hm, heq, Real.exp_add] at he
    apply le_of_mul_le_mul_right _ (Real.exp_pos (h*b))
    linarith
  refine ⟨b,hb,?_⟩
  have hj := hS.intervalIntegrable b m (μ := volume)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union _ measurableSet_Ioi hj.1 hright,
    ← intervalIntegral.integral_of_le hb.le]
  · apply le_of_mul_le_mul_left _ hh
    unfold H at hb'
    have htail' := (le_div_iff₀ hh).mp htail
    linarith [congrArg (fun z => Real.exp 1 * S m * z) hbm]
  exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy

theorem solution (W : Measure ℝ) [IsProbabilityMeasure W]
    (hW : LogConcaveDensity W) (hnn : W (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ => x) W) :
    ENNReal.ofReal (Real.exp (-1)) ≤ W (Set.Ici (∫ x, x ∂W)) := by
  obtain ⟨f,hf,hn,hw,hl⟩ := hW
  have : NullSingletonClass W := by rw [hw]; infer_instance
  have hpos : ∀ᵐ x ∂W, 0 < f x := by
    rw [hw, ae_withDensity_iff hf.ennreal_ofReal]
    exact Filter.Eventually.of_forall fun x h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)
  have hfin : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ∞ := by
    have h : W Set.univ = 1 := measure_univ
    rw [hw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h ▸ ENNReal.one_ne_top
  have hi : Integrable f := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using
      integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable hfin
  let S (x : ℝ) := W.real (Set.Ici x)
  have hs (x : ℝ) : S x = ∫ y in Set.Ioi x, f y := by
    unfold S
    rw [measureReal_def, hw, withDensity_apply _ measurableSet_Ici, ← integral_Ici_eq_integral_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall hn),
      ENNReal.toReal_ofReal (integral_nonneg hn)]
  let m := ∫ x, x ∂W
  obtain ⟨hfm,hsm⟩ := mean_interior W f hpos hl hint m rfl
  obtain ⟨b,hb,he⟩ := tail_estimate f hi hl m hfm S hs hsm
  have hsub := hint.sub (integrable_const b)
  have hmax : Integrable (fun x => max (x-b) 0) W := hsub.sup (integrable_const 0)
  have bound : m - b ≤ ∫ u in Set.Ioi b, S u := by
    have h1 : m-b = ∫ x, x-b ∂W := by rw [integral_sub hint (integrable_const _)]; simp [m]
    rw [h1, ← shift_tail]
    refine le_trans (integral_mono hsub hmax (fun x => le_max_left _ _)) ?_
    rw [hmax.integral_eq_integral_meas_le (Filter.Eventually.of_forall fun _ => le_max_right _ _)]
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change W.real {x | t ≤ max (x-b) 0} = W.real (Set.Ici (b+t))
    congr 1
    ext x
    simp [le_max_iff, not_le_of_gt (show 0 < t from ht)]
    constructor <;> intro <;> linarith
  have h1 : 1 ≤ Real.exp 1 * S m := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hb)
    rw [one_mul]; exact bound.trans he
  apply ENNReal.ofReal_le_of_le_toReal
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact h1
