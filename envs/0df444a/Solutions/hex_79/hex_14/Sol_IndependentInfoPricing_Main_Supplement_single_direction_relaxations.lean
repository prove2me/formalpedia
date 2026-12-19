-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.single_direction_relaxations
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:56:28.609465+00:00
-- url     : https://prove2.me/submissions/4f0bfa5a-2e6d-4667-b094-3271f301f38d

import Definitions.hex_90.hex_f6.Def_IndependentInfoPricing_Main_Supplement_TwoItem

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement
open Filter Topology

variable {D : Measure ℝ} {f : ℝ → ℝ≥0∞}

private lemma support_eq (D : Measure ℝ) : lawSupport D = D.support := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hx U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    rw [Real.ball_eq_Ioo] at hsub
    exact (hx r hr).trans_le (measure_mono hsub)
  · intro hx r hr
    exact hx _ (Ioo_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r))

private lemma support_left (hD : MagnitudeScope D f) :
    ∃ l : ℝ, l ∈ lawSupport D ∧ 0 ≤ l ∧ (∀ x ∈ lawSupport D, l ≤ x) ∧ survival D l = 1 := by
  have := hD.2.1.1
  rw [support_eq]
  have hlo : (0 : ℝ) ∈ lowerBounds D.support := by
    intro x hx
    by_contra! h
    exact ((Measure.mem_support_iff_forall x).mp hx _ (Iio_mem_nhds h)).ne' hD.1
  have hne := Measure.nonempty_support (μ := D) (by intro h; simpa [h] using measure_univ (μ := D))
  have hb : BddBelow D.support := ⟨0, hlo⟩
  have hl := Measure.isClosed_support.csInf_mem hne hb
  refine ⟨_, hl, hlo hl, fun _ hx => csInf_le hb hx, ?_⟩
  have hp : D (Set.Ici (sInf D.support)) = 1 := by
    apply (prob_compl_eq_zero_iff measurableSet_Ici).mp
    exact measure_mono_null (Set.compl_subset_compl.mpr (fun _ hx => csInf_le hb hx))
      Measure.measure_compl_support
  rw [survival, hp, ENNReal.toReal_one]

private lemma inside_between (hD : MagnitudeScope D f) {x y z : ℝ}
    (hx : x ∈ lawSupport D) (hy : y ∈ lawSupport D) (hz : z ∈ Set.Ioo x y) :
    z ∈ interior (lawSupport D) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds hz.1 hz.2)
    (hD.2.1.2.2.2.1.out hx hy))

private lemma inside_tail (hD : MagnitudeScope D f) {l x : ℝ} (hl : l ∈ lawSupport D)
    (hlx : l < x) (hx : 0 < survival D x) : x ∈ interior (lawSupport D) := by
  have : NullSingletonClass D := by rw [hD.2.1.2.2.1]; infer_instance
  have hp := (ENNReal.toReal_pos_iff.mp hx).1
  rw [← measure_congr (Ioi_ae_eq_Ici (μ := D))] at hp
  by_contra hn
  apply hp.ne'
  apply measure_mono_null _ (Measure.measure_compl_support (μ := D))
  intro y hy hys
  rw [← support_eq] at hys
  exact hn (inside_between hD hl hys ⟨hlx, hy⟩)

private lemma tail_anti (hD : MagnitudeScope D f) : Antitone (survival D) := by
  have := hD.2.1.1
  exact fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr h)

private lemma survival_calculus (hD : MagnitudeScope D f) :
    Continuous (survival D) ∧ ∀ x ∈ interior (lawSupport D),
      HasDerivAt (survival D) (-(f x).toReal) x := by
  have := hD.2.1.1
  obtain ⟨_, hm, he, _, _, hc⟩ := hD.2.1
  let g := fun t => (f t).toReal
  have hfin : (∫⁻ x, f x) ≠ ∞ := by
    have h : D Set.univ = 1 := measure_univ
    rw [he, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] at h
    exact h ▸ ENNReal.one_ne_top
  have hg : Integrable g := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have tail (x : ℝ) : survival D x = ∫ t in Set.Ioi x, g t := by
    rw [← integral_Ici_eq_integral_Ioi, survival, he, withDensity_apply f measurableSet_Ici]
    exact (integral_toReal hm.aemeasurable (ae_restrict_of_ae (ae_lt_top hm hfin))).symm
  have diff (a b : ℝ) (hab : a ≤ b) : survival D a = (∫ t in a..b, g t) + survival D b := by
    rw [tail, tail, intervalIntegral.integral_of_le hab, ← setIntegral_union _ measurableSet_Ioi
      hg.integrableOn hg.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hab]
    exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy
  have form : survival D = fun x => survival D 0 - ∫ t in (0 : ℝ)..x, g t := by
    funext x
    rcases le_total 0 x with h | h
    · linarith [diff 0 x h]
    · rw [intervalIntegral.integral_symm]
      linarith [diff x 0 h]
  rw [form]
  refine ⟨continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ => hg.intervalIntegrable) _), ?_⟩
  intro x hx
  have hcx : ContinuousAt g x := hc.continuousOn.continuousAt (isOpen_interior.mem_nhds hx)
  exact (intervalIntegral.integral_hasDerivAt_right hg.intervalIntegrable
    hm.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter hcx).const_sub _

private lemma revenue_enn (hD : MagnitudeScope D f) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (revenueCurve D p) = ENNReal.ofReal p * D (Set.Ici p) := by
  have := hD.2.1.1
  rw [revenueCurve, survival, ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal (measure_ne_top D _)]

private lemma optimum (hD : MagnitudeScope D f) :
    ∃ q : ℝ, 0 ≤ q ∧ scalarRevenue D = ENNReal.ofReal (revenueCurve D q) ∧
      ∀ p : ℝ, 0 ≤ p → revenueCurve D p ≤ revenueCurve D q := by
  obtain ⟨q, hq, he⟩ := hD.2.2
  rw [← revenue_enn hD hq] at he
  refine ⟨q, hq, he, fun p hp => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)).mp
  rw [← he, revenue_enn hD hp]
  exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)

private lemma adjusted_slope (hD : MagnitudeScope D f) {a b : ℝ}
    (ha : a ∈ lawSupport D) (hb : b ∈ lawSupport D) (hab : a < b) (c : ℝ) :
    ∃ z ∈ interior (lawSupport D), a < z ∧ z < b ∧
    (b + c) * survival D b - (a + c) * survival D a =
      (b - a) * (f z).toReal * (-virtualValue D f z - c) := by
  obtain ⟨hc, hd⟩ := survival_calculus hD
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope
    (fun x => (x + c) * survival D x) (fun x => 1 * survival D x + (x+c) * (-(f x).toReal))
    hab ((continuous_id.add continuous_const).mul hc).continuousOn
    (fun x hx => ((hasDerivAt_id' x).add_const c).mul (hd x (inside_between hD ha hb hx)))
  have hi := inside_between hD ha hb hz
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hi
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  refine ⟨z, hi, hz.1, hz.2, ?_⟩
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he, virtualValue]
  field_simp
  ring

private lemma support_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t p : ℝ} (ht : t ∈ interior (lawSupport D)) (hp : p ∈ lawSupport D) :
    (p + reverseVirtual D f t) * survival D p ≤ (t + reverseVirtual D f t) * survival D t := by
  rcases lt_trichotomy p t with h | rfl | h
  · obtain ⟨z, hz, _, hzt, he⟩ := adjusted_slope hD hp (interior_subset ht) h (reverseVirtual D f t)
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonneg.mpr (neg_le_neg (hreg hz ht hzt.le)))
  · exact le_rfl
  · obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset ht) hp h (reverseVirtual D f t)
    apply sub_nonpos.mp
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr h.le) ENNReal.toReal_nonneg)
      (sub_nonpos.mpr (neg_le_neg (hreg ht hz htz.le)))

private lemma below_one (hD : MagnitudeScope D f) (x : ℝ) : survival D x ≤ 1 := by
  have := hD.2.1.1
  exact measureReal_le_one

private lemma good_sign (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t q : ℝ} (hti : t ∈ interior (lawSupport D)) (hqi : q ∈ lawSupport D)
    (htq : t < q) (hrev : revenueCurve D t ≤ revenueCurve D q) :
    0 ≤ reverseVirtual D f t := by
  obtain ⟨z, hz, htz, _, he⟩ := adjusted_slope hD (interior_subset hti) hqi htq 0
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 z hz
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  simp only [add_zero, sub_zero] at he
  rw [reverseVirtual]
  apply le_trans _ (neg_le_neg (hreg hti hz htz.le))
  apply nonneg_of_mul_nonneg_right _ (mul_pos (sub_pos.mpr htq) hf)
  rw [← he]
  exact sub_nonneg.mpr hrev

private lemma global_line (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (hti : t ∈ interior (lawSupport D)) (ht : 0 ≤ t)
    (hc : 0 ≤ reverseVirtual D f t) {y : ℝ} (hy : 0 ≤ y) :
    (y + reverseVirtual D f t) * survival D y ≤ (t + reverseVirtual D f t) * survival D t := by
  obtain ⟨l, hl, _, _, hls⟩ := support_left hD
  rcases le_or_gt y l with h | h
  · apply le_trans _ (support_line hD hreg hti hl)
    rw [hls, mul_one]
    exact (mul_le_of_le_one_right (add_nonneg hy hc) (below_one hD y)).trans (by linarith)
  rcases (show 0 ≤ survival D y from ENNReal.toReal_nonneg).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact mul_nonneg (add_nonneg ht hc) ENNReal.toReal_nonneg
  exact support_line hD hreg hti (interior_subset (inside_tail hD hl h he))

private lemma has_plane (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ p ∈ Set.Icc (0 : ℝ) t, ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D p + m * (y - t) := by
  obtain ⟨q, hq, _, hmax⟩ := optimum hD
  by_cases h : ∃ p ∈ Set.Icc (0 : ℝ) t, revenueCurve D q ≤ revenueCurve D p
  · obtain ⟨p, hp, hu⟩ := h
    refine ⟨p, hp, 0, ⟨le_rfl, zero_le_one⟩, fun y hy => ?_⟩
    simpa using (hmax y hy).trans hu
  have htq : t < q := lt_of_not_ge fun e => h ⟨q, ⟨hq, e⟩, le_rfl⟩
  have hq0 : 0 < revenueCurve D q := by
    by_contra! he
    exact h ⟨0, ⟨le_rfl, ht⟩, by simpa [revenueCurve] using he⟩
  obtain ⟨l, hl, hl0, _, hls⟩ := support_left hD
  refine ⟨t, ⟨ht, le_rfl⟩, ?_⟩
  rcases le_or_gt t l with ht' | ht'
  · have ht1 : survival D t = 1 := le_antisymm (below_one hD t) (hls ▸ tail_anti hD ht')
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun y hy => ?_⟩
    rw [revenueCurve, revenueCurve, ht1]
    linarith [mul_le_of_le_one_right hy (below_one hD y)]
  have hsq : 0 < survival D q := pos_of_mul_pos_right hq0 hq
  have hti := inside_tail hD hl ht' (hsq.trans_le (tail_anti hD htq.le))
  have hqi := inside_tail hD hl (ht'.trans htq) hsq
  let c := reverseVirtual D f t
  have hc : 0 ≤ c := good_sign hD hreg hti (interior_subset hqi) htq (hmax t ht)
  have ht0 := hl0.trans_lt ht'
  have hs : 0 ≤ survival D t := ENNReal.toReal_nonneg
  have htc := add_pos_of_pos_of_nonneg ht0 hc
  refine ⟨c * survival D t / (t + c), ⟨by positivity, (div_le_one htc).mpr ?_⟩, ?_⟩
  · linarith [mul_le_of_le_one_right hc (below_one hD t)]
  intro y hy
  have line : (y + c) * survival D y ≤ (t + c) * survival D t := global_line hD hreg hti ht hc hy
  rw [revenueCurve, revenueCurve]
  field_simp
  by_cases hy0 : y = 0
  · subst y
    nlinarith [mul_nonneg (sq_nonneg t) hs]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hy (Ne.symm hy0)) hc)
  nlinarith only [mul_le_mul_of_nonneg_left line (mul_nonneg hy htc.le),
    mul_nonneg (mul_nonneg hc hs) (sq_nonneg (y - t))]

private lemma cap_bounds (hD : MagnitudeScope D f) {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (revenueCurve D '' Set.Icc 0 t) := by
  refine ⟨t, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans hp.2

private lemma capped_plane (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t : ℝ} (ht : 0 ≤ t) : ∃ m ∈ Set.Icc (0 : ℝ) 1,
      ∀ y : ℝ, 0 ≤ y → cappedRevenue D y ≤ cappedRevenue D t + m * (y - t) := by
  obtain ⟨p, hp, m, hm, he⟩ := has_plane hD hreg ht
  have hpt : revenueCurve D p ≤ cappedRevenue D t := le_csSup (cap_bounds hD ht) ⟨p, hp, rfl⟩
  refine ⟨m, hm, fun y hy => csSup_le ⟨_, 0, ⟨le_rfl, hy⟩, rfl⟩ ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (he z hz.1).trans (add_le_add hpt (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hz.2 t) hm.1))

private lemma cap_properties (D : Measure ℝ) (hD : RegularMagnitude D) :
    MonotoneOn (cappedRevenue D) (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ici 0) (cappedRevenue D) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (cappedRevenue D) a b) ∧
    cappedRevenue D 0 = 0 ∧
    ∀ z : ℝ, 0 ≤ z → 0 ≤ cappedRevenue D z ∧ cappedRevenue D z ≤ z := by
  obtain ⟨f, hD, hreg⟩ := hD
  have bounds (t : ℝ) (ht : 0 ≤ t) : 0 ≤ cappedRevenue D t ∧ cappedRevenue D t ≤ t := by
    constructor
    · have h : revenueCurve D 0 ≤ cappedRevenue D t :=
        le_csSup (cap_bounds hD ht) ⟨0, ⟨le_rfl, ht⟩, rfl⟩
      simpa [revenueCurve] using h
    · refine csSup_le ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans hp.2
  have hm : MonotoneOn (cappedRevenue D) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact csSup_le_csSup (cap_bounds hD hy) ⟨_, 0, ⟨le_rfl, hx⟩, rfl⟩
      (Set.image_mono (Set.Icc_subset_Icc_right hxy))
  refine ⟨hm, ⟨convex_Ici _, ?_⟩, ?_, le_antisymm (bounds 0 le_rfl).2 (bounds 0 le_rfl).1, bounds⟩
  · intro x hx y hy a b ha hb hab
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    simp only [smul_eq_mul]
    let t := a*x+b*y
    have ht : 0 ≤ t := by unfold t; positivity
    obtain ⟨m, _, he⟩ := capped_plane hD hreg ht
    change _ ≤ cappedRevenue D t
    calc
      _ ≤ a * (cappedRevenue D t + m * (x-t)) + b * (cappedRevenue D t + m * (y-t)) :=
        add_le_add (mul_le_mul_of_nonneg_left (he x hx) ha) (mul_le_mul_of_nonneg_left (he y hy) hb)
      _ = cappedRevenue D t := by
        have eq : a*x+b*y=t := rfl
        linear_combination (cappedRevenue D t - m*t) * hab + m * eq
  · intro a b ha hab
    have hl : LipschitzOnWith 1 (cappedRevenue D) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      have hx' := ha.trans hx.1
      have hy' := ha.trans hy.1
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      wlog h : y ≤ x generalizing x y
      · rw [abs_sub_comm, abs_sub_comm x y]
        exact this y hy x hx hy' hx' (le_of_not_ge h)
      rw [abs_of_nonneg (sub_nonneg.mpr (hm hy' hx' h)), abs_of_nonneg (sub_nonneg.mpr h)]
      obtain ⟨m, hmem, he⟩ := capped_plane hD hreg hy'
      linarith [he x hx', mul_le_of_le_one_left (sub_nonneg.mpr h) hmem.2]
    exact hl.absolutelyContinuousOnInterval

private abbrev Grid := {q : ℚ // 0 ≤ q}

private def priceStep (p : ℝ → ℝ) (c : ℝ) (q : Grid) : ℝ → ℝ≥0∞ :=
  (Set.Ici ((q.val:ℝ)/c)).indicator (fun _ => ENNReal.ofReal (p q.val))

private def gridMax (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) (x : ℝ) : ℝ≥0∞ :=
  U.sup fun q => priceStep p c q x

private lemma grid_meas (p : ℝ → ℝ) (c : ℝ) (U : Finset Grid) : Measurable (gridMax p c U) := by
  induction U using Finset.induction_on with
  | empty => unfold gridMax; simp only [Finset.sup_empty]; exact measurable_const
  | @insert q U h ih =>
    have hm : Measurable (priceStep p c q) := measurable_const.indicator measurableSet_Ici
    unfold gridMax; simp only [Finset.sup_insert]
    exact hm.sup ih

private lemma cap_grid (D : Measure ℝ) (hn : ∀ᵐ x ∂D, 0 ≤ x)
    (a p : ℝ → ℝ) (ha : ∀ x : ℝ, 0 ≤ x → a x ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ x : ℝ, 0 ≤ x → p x ≤ x*a x)
    (hic : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → x*a y - p y ≤ x*a x - p x)
    {y : ℝ} (hy : 0 ≤ y) (hp : ∀ x : ℝ, 0 ≤ x → p x ∈ Set.Icc (0:ℝ) y)
    (hD : RegularMagnitude D) : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ ENNReal.ofReal (cappedRevenue D y) := by
  obtain ⟨f,hD,hreg⟩ := hD
  obtain ⟨b,hb,plane⟩ := capped_plane hD hreg hy
  let K := cappedRevenue D y - b*y
  have supp (r : ℝ) (hr : 0 ≤ r) : revenueCurve D r ≤ K + b*r := by
    have hcap : revenueCurve D r ≤ cappedRevenue D r := le_csSup (cap_bounds hD hr) ⟨r,⟨hr,le_rfl⟩,rfl⟩
    unfold K; linarith [plane r hr]
  have hk : 0 ≤ K := by simpa [revenueCurve] using supp 0 le_rfl
  have hb0 := hb.1
  have hmono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : a x ≤ a y ∧ p x ≤ p y := by
    have h1 := hic x hx y (hx.trans h)
    have h2 := hic y (hx.trans h) x hx
    have he : a x ≤ a y := by
      rcases h.eq_or_lt with rfl | ht
      · exact le_rfl
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ht); linarith
    exact ⟨he, by linarith [mul_le_mul_of_nonneg_left he hx]⟩
  have aux (c : ℝ) (hc : 1 < c) : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤
      ENNReal.ofReal (c*K+b*y) := by
    have hc0 : 0 < c := by linarith
    have nonneg (q : Grid) : (0:ℝ) ≤ q.val := by exact_mod_cast q.property
    have bound (U : Finset Grid) (A P : ℝ) (hA : 0 ≤ A) (hP : 0 ≤ P)
        (hu : ∀ q ∈ U, a q.val ≤ A ∧ p q.val ≤ P) :
        (∫⁻ x, gridMax p c U x ∂D) ≤ ENNReal.ofReal (c*K*A+b*P) := by
      induction U using Finset.induction_on_max generalizing A P with
      | empty => simp [gridMax]
      | insert u U hlt ih =>
        have hu0 := nonneg u
        have pre : ∃ z w : ℝ, 0 ≤ z ∧ 0 ≤ w ∧ z ≤ a u.val ∧ w ≤ p u.val ∧
            (∀ q ∈ U, a q.val ≤ z ∧ p q.val ≤ w) ∧
            p u.val - w ≤ (u.val:ℝ) * (a u.val - z) ∧
            ∀ x ∈ Set.Ici ((u.val:ℝ)/c), ENNReal.ofReal w ≤ gridMax p c U x := by
          by_cases he : U.Nonempty
          · obtain ⟨q,hq,hqmax⟩ := U.exists_max_image (fun q => (q.val:ℝ)) he
            have hqu : (q.val:ℝ) ≤ u.val := by exact_mod_cast (hlt q hq : q.val < u.val).le
            have h := hmono (nonneg q) hqu
            refine ⟨a q.val,p q.val,(ha _ (nonneg q)).1,(hp _ (nonneg q)).1,h.1,h.2,
              fun r hr => hmono (nonneg r) (hqmax r hr), by linarith [hic _ hu0 _ (nonneg q)],?_⟩
            intro x hx
            apply le_trans _ (Finset.le_sup (f := fun i => priceStep p c i x) hq)
            rw [priceStep,Set.indicator_of_mem (show x ∈ Set.Ici ((q.val:ℝ)/c) from
              (div_le_div_of_nonneg_right hqu hc0.le).trans hx)]
          · rw [Finset.not_nonempty_iff_eq_empty.mp he]
            exact ⟨0,0,le_rfl,le_rfl,(ha _ hu0).1,(hp _ hu0).1,by simp,by simpa using hir _ hu0,by simp⟩
        obtain ⟨z,w,hz,hw,hz',hw',hprev,hd,hold⟩ := pre
        let δ := p u.val - w
        let d := a u.val - z
        have hδ : 0 ≤ δ := sub_nonneg.mpr hw'
        have hd0 : 0 ≤ d := sub_nonneg.mpr hz'
        let r := δ / (c*d)
        have hr : 0 ≤ r := div_nonneg hδ (mul_nonneg hc0.le hd0)
        have hrl : r ≤ (u.val:ℝ)/c ∧ δ = c*d*r := by
          rcases hd0.eq_or_lt with h | h
          · have he : δ = 0 := by change δ ≤ (u.val:ℝ)*d at hd; rw [← h,mul_zero] at hd; exact le_antisymm hd hδ
            simp [r,he,div_nonneg hu0 hc0.le]
          · refine ⟨(div_le_div_iff₀ (by positivity : 0 < c*d) hc0).mpr ?_,by unfold r; field_simp⟩
            change δ ≤ (u.val:ℝ)*d at hd
            linarith [mul_le_mul_of_nonneg_left hd hc0.le]
        have hstep : (∫⁻ x, gridMax p c (insert u U) x ∂D) ≤
            ∫⁻ x, gridMax p c U x + (Set.Ici r).indicator (fun _ => ENNReal.ofReal δ) x ∂D := by
          apply lintegral_mono
          intro x
          simp only [gridMax,Finset.sup_insert]
          refine sup_le ?_ (le_add_right le_rfl)
          by_cases hx : x ∈ Set.Ici ((u.val:ℝ)/c)
          · rw [priceStep,Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ Set.Ici r from hrl.1.trans hx)]
            refine le_trans ?_ (add_le_add (hold x hx) le_rfl)
            rw [← ENNReal.ofReal_add hw hδ,show w+δ = p u.val by unfold δ; ring]
          · rw [priceStep,Set.indicator_of_notMem hx]; exact bot_le
        rw [lintegral_add_left (grid_meas p c U),lintegral_indicator_const measurableSet_Ici] at hstep
        have hi : ENNReal.ofReal δ * D (Set.Ici r) ≤ ENNReal.ofReal (c*K*d+b*δ) := by
          have := hD.2.1.1
          rw [← ENNReal.ofReal_toReal (measure_ne_top D (Set.Ici r)), ← ENNReal.ofReal_mul hδ]
          apply ENNReal.ofReal_le_ofReal
          rw [hrl.2,← survival]
          have h := supp r hr
          unfold revenueCurve at h
          linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hc0.le hd0)]
        refine hstep.trans ((add_le_add (ih z w hz hw hprev) hi).trans ?_)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨h1,h2⟩ := hu u (Finset.mem_insert_self _ _)
        unfold d δ
        linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc0.le hk),mul_le_mul_of_nonneg_left h2 hb0]
    have hdom : (∫⁻ x, ENNReal.ofReal (p x) ∂D) ≤ ∫⁻ x, ⨆ U : Finset Grid, gridMax p c U x ∂D := by
      apply lintegral_mono_ae
      filter_upwards [hn] with x hx
      rcases hx.eq_or_lt with h | h
      · subst x
        rw [ENNReal.ofReal_of_nonpos (by simpa using hir 0 le_rfl)]; exact bot_le
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x*c by nlinarith)
      let t : Grid := ⟨q, by exact_mod_cast (h.trans hq).le⟩
      refine le_iSup_of_le ({t} : Finset Grid) ?_
      rw [gridMax,Finset.sup_singleton,priceStep,Set.indicator_of_mem
        (show x ∈ Set.Ici ((t.val:ℝ)/c) from (div_le_iff₀ hc0).mpr hq'.le)]
      exact ENNReal.ofReal_le_ofReal (hmono h.le hq.le).2
    have hdir : Directed (· ≤ ·) (gridMax p c) := fun U V => ⟨U ∪ V,
      fun x => Finset.sup_mono Finset.subset_union_left,fun x => Finset.sup_mono Finset.subset_union_right⟩
    rw [lintegral_iSup_directed (fun U => (grid_meas p c U).aemeasurable) hdir] at hdom
    exact hdom.trans (iSup_le fun U => by
      simpa using bound U 1 y zero_le_one hy (fun q _ => ⟨(ha _ (nonneg q)).2,(hp _ (nonneg q)).2⟩))
  have hcont : Continuous (fun c => ENNReal.ofReal (c*K+b*y)) :=
    ENNReal.continuous_ofReal.comp (show Continuous (fun c => c*K+b*y) by fun_prop)
  have hlim := (hcont.continuousWithinAt (x:=1) (s:=Set.Ioi 1)).tendsto
  rw [one_mul,show K+b*y = cappedRevenue D y by unfold K; ring] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with c hc
  exact aux c hc

private def vec (x y : ℝ) : Values (Fin 2) := fun i => if i = 0 then x else -y

private lemma vec_meas : Measurable (fun u : ℝ × ℝ => vec u.1 u.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i <;> simp [vec] <;> fun_prop

private lemma law_vec (X Y : Measure ℝ) [IsProbabilityMeasure X] [IsProbabilityMeasure Y] :
    twoItemLaw X Y = Measure.map (fun u : ℝ × ℝ => vec u.1 u.2) (X.prod Y) := by
  have : ∀ i, IsProbabilityMeasure (oppositeLaw X Y i) := by
    intro i
    unfold oppositeLaw; split; infer_instance; exact Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.pi_eq
  intro A hA
  have he : (fun u : ℝ × ℝ => vec u.1 u.2) ⁻¹' Set.univ.pi A =
      (A 0) ×ˢ ((fun y : ℝ => -y) ⁻¹' A 1) := by
    ext; simp [Set.mem_pi,Fin.forall_fin_two,vec]
  rw [Measure.map_apply vec_meas (MeasurableSet.pi (Set.to_countable _) (fun i _ => hA i)),
    he,Measure.prod_prod,Fin.prod_univ_two]
  simp only [oppositeLaw,show (1:Fin 2) ≠ 0 by decide,↓reduceIte]
  rw [Measure.map_apply (by fun_prop) (hA 1)]

private lemma plus_slice (X : Measure ℝ) (hx : RegularMagnitude X)
    (hX : ∀ᵐ x ∂X, 0 ≤ x) (m : DirectMechanism (Fin 2)) (y : ℝ) (hy : 0 ≤ y)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ m.price (vec x y) ∧ ∀ i, m.allocation (vec x y) i ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ x : ℝ, 0 ≤ x → outside (vec x y) ≤ dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y))
    (hic : ∀ x : ℝ, 0 ≤ x → ∀ z : ℝ, 0 ≤ z → dot (vec x y) (m.allocation (vec z y)) - m.price (vec z y) ≤
      dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y)) :
    (∫⁻ x, ENNReal.ofReal (m.price (vec x y)) ∂X) ≤ ENNReal.ofReal (cappedRevenue X y) := by
  let a (x : ℝ) := m.allocation (vec x y) 0
  let p (x : ℝ) := m.price (vec x y) + y*m.allocation (vec x y) 1
  have hle (x : ℝ) (h : 0 ≤ x) : m.price (vec x y) ≤ p x := le_add_of_nonneg_right
    (mul_nonneg hy ((hp x h).2 1).1)
  have hd (x z : ℝ) : dot (vec x y) (m.allocation (vec z y)) - m.price (vec z y) = x*a z - p z := by
    simp [dot,Fin.sum_univ_two,a,p,vec]; ring
  have h0 (x : ℝ) (h : 0 ≤ x) : 0 ≤ x*a x - p x ∧ x-y ≤ x*a x - p x := by
    have hi := hir x h
    rw [hd, outside,Fin.sum_univ_two] at hi
    simpa only [vec,↓reduceIte,show (1:Fin 2) ≠ 0 by decide, max_le_iff,sub_eq_add_neg] using hi
  apply le_trans (b:=∫⁻ x, ENNReal.ofReal (p x) ∂X)
  · exact lintegral_mono_ae (hX.mono fun x h => ENNReal.ofReal_le_ofReal (hle x h))
  refine cap_grid X hX a p (fun x h => (hp x h).2 0) (fun x h => sub_nonneg.mp (h0 x h).1)
    ?_ hy ?_ hx
  · intro x h z hz
    simpa only [hd] using hic x h z hz
  intro x h
  refine ⟨(hp _ h).1.trans (hle x h), ?_⟩
  have ha : a x ≤ 1 := ((hp x h).2 0).2
  linarith [(h0 x h).2, mul_le_of_le_one_right h ha]

private lemma minus_slice (Y : Measure ℝ) (hy : RegularMagnitude Y)
    (hY : ∀ᵐ y ∂Y, 0 ≤ y) (m : DirectMechanism (Fin 2)) (x : ℝ) (hx : 0 ≤ x)
    (hp : ∀ y : ℝ, 0 ≤ y → 0 ≤ m.price (vec x y) ∧ ∀ i, m.allocation (vec x y) i ∈ Set.Icc (0:ℝ) 1)
    (hir : ∀ y : ℝ, 0 ≤ y → outside (vec x y) ≤ dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y))
    (hic : ∀ y : ℝ, 0 ≤ y → ∀ z : ℝ, 0 ≤ z → dot (vec x y) (m.allocation (vec x z)) - m.price (vec x z) ≤
      dot (vec x y) (m.allocation (vec x y)) - m.price (vec x y)) :
    (∫⁻ y, ENNReal.ofReal (m.price (vec x y)) ∂Y) ≤ ENNReal.ofReal (cappedRevenue Y x) := by
  let a (y : ℝ) := 1-m.allocation (vec x y) 1
  let p (y : ℝ) := m.price (vec x y) + x*(1-m.allocation (vec x y) 0)
  have ha (y : ℝ) (h : 0 ≤ y) : a y ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ((hp y h).2 1).2,
    sub_le_self _ ((hp y h).2 1).1⟩
  have hle (y : ℝ) (h : 0 ≤ y) : m.price (vec x y) ≤ p y := le_add_of_nonneg_right
    (mul_nonneg hx (sub_nonneg.mpr ((hp y h).2 0).2))
  have hd (y z : ℝ) : dot (vec x y) (m.allocation (vec x z)) - m.price (vec x z) = y*a z - p z + (x-y) := by
    simp [dot,Fin.sum_univ_two,a,p,vec]; ring
  have h0 (y : ℝ) (h : 0 ≤ y) : 0 ≤ y*a y - p y ∧ y-x ≤ y*a y - p y := by
    have hi := hir y h
    rw [hd, outside,Fin.sum_univ_two] at hi
    simp only [vec,↓reduceIte,show (1:Fin 2) ≠ 0 by decide, max_le_iff] at hi
    constructor <;> linarith [hi.1,hi.2]
  apply le_trans (b:=∫⁻ y, ENNReal.ofReal (p y) ∂Y)
  · exact lintegral_mono_ae (hY.mono fun y h => ENNReal.ofReal_le_ofReal (hle y h))
  refine cap_grid Y hY a p ha (fun y h => sub_nonneg.mp (h0 y h).1) ?_ hx ?_ hy
  · intro y h z hz
    have hu := hic y h z hz
    rw [hd,hd] at hu
    linarith
  intro y h
  exact ⟨(hp _ h).1.trans (hle y h), by linarith [(h0 y h).2,mul_le_of_le_one_right h (ha y h).2]⟩

private lemma upper_slices (X Y : Measure ℝ) (hX : RegularMagnitude X) (hY : RegularMagnitude Y) :
    sliceValue true (twoItemLaw X Y) ≤ relValue X Y ∧ sliceValue false (twoItemLaw X Y) ≤ relValue Y X := by
  obtain ⟨fx,hx,hrx⟩ := hX
  obtain ⟨fy,hy,hry⟩ := hY
  have := hx.2.1.1
  have := hy.2.1.1
  have hae : ∀ᵐ x ∂X, 0 ≤ x := by simpa [ae_iff,Set.Iio] using hx.1
  have hbe : ∀ᵐ y ∂Y, 0 ≤ y := by simpa [ae_iff,Set.Iio] using hy.1
  let e : (ℝ × ℝ) ≃ᵐ Values (Fin 2) := {
    toFun := fun p => vec p.1 p.2
    invFun := fun v => (v 0,-v 1)
    left_inv := by intro p; simp [vec]
    right_inv := by intro v; funext i; fin_cases i <;> simp [vec]
    measurable_toFun := vec_meas
    measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1).neg }
  have mp : MeasurePreserving e (X.prod Y) (twoItemLaw X Y) := ⟨vec_meas,(law_vec _ _).symm⟩
  have swap : MeasurePreserving Prod.swap (Y.prod X) (X.prod Y) := Measure.measurePreserving_swap
  have hq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : vec x y ∈ quadrant := by simp [quadrant,vec,hx,hy]
  constructor
  · refine iSup_le fun m => iSup_le fun hm => ?_
    rw [revenue,← mp.lintegral_comp_emb e.measurableEmbedding]
    rw [← swap.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
    apply le_trans (lintegral_prod_le _)
    apply lintegral_mono_ae
    filter_upwards [hbe] with y h
    exact plus_slice X ⟨_,hx,hrx⟩ hae m y h (fun x h' => hm.1.2.2 _ (hq _ _ h' h))
      (fun x h' => hm.2.2 _ (hq _ _ h' h)) (fun x h' z hz => hm.2.1 _ (hq _ _ h' h) _ (hq _ _ hz h) rfl)
  refine iSup_le fun m => iSup_le fun hm => ?_
  rw [revenue,← mp.lintegral_comp_emb e.measurableEmbedding]
  apply le_trans (lintegral_prod_le _)
  apply lintegral_mono_ae
  filter_upwards [hae] with x h
  exact minus_slice Y ⟨_,hy,hry⟩ hbe m x h (fun y h' => hm.1.2.2 _ (hq _ _ h h'))
    (fun y h' => hm.2.2 _ (hq _ _ h h')) (fun y h' z hz => hm.2.1 _ (hq _ _ h h') _ (hq _ _ h hz) rfl)

private lemma cap_formula (hD : MagnitudeScope D f) (hr : Regular D f) :
    0 ≤ monopolyPrice D ∧ ∀ x : ℝ, 0 ≤ x →
      cappedRevenue D x = revenueCurve D (min x (monopolyPrice D)) := by
  let q := monopolyPrice D
  let A := {p : ℝ | 0 ≤ p ∧ scalarRevenue D = ENNReal.ofReal p * D (Set.Ici p)}
  have eq : A = Set.Ici 0 ∩ {p | scalarRevenue D = ENNReal.ofReal (revenueCurve D p)} := by
    ext p
    change (_ ∧ _) ↔ (_ ∧ _)
    by_cases hp : 0 ≤ p
    · simp [hp,revenue_enn hD hp]
    · simp [hp]
  have hcont : Continuous (revenueCurve D) := continuous_id.mul (survival_calculus hD).1
  have hclosed : IsClosed A := by
    rw [eq]
    exact isClosed_Ici.inter (isClosed_eq continuous_const (ENNReal.continuous_ofReal.comp hcont))
  have hm : q ∈ A := hclosed.csInf_mem (show A.Nonempty from hD.2.2) ⟨0,fun _ h => h.1⟩
  have hq : 0 ≤ q := hm.1
  have hev : scalarRevenue D = ENNReal.ofReal (revenueCurve D q) := hm.2.trans (revenue_enn hD hq).symm
  have hmax (p : ℝ) (hp : 0 ≤ p) : revenueCurve D p ≤ revenueCurve D q := by
    apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ revenueCurve D q from mul_nonneg hq ENNReal.toReal_nonneg)).mp
    rw [← hev,revenue_enn hD hp]
    exact le_iSup_of_le p (le_iSup_of_le hp le_rfl)
  refine ⟨hq,fun x hx => ?_⟩
  apply le_antisymm _ (le_csSup (cap_bounds hD hx) ⟨min x q,⟨le_min hx hq,min_le_left _ _⟩,rfl⟩)
  refine csSup_le ⟨_,0,⟨le_rfl,hx⟩,rfl⟩ ?_
  rintro _ ⟨p,hp,rfl⟩
  change revenueCurve D p ≤ revenueCurve D (min x q)
  rcases le_or_gt q x with h | h
  · rw [min_eq_right h]; exact hmax p hp.1
  rw [min_eq_left h.le]
  obtain ⟨l,hl,hl0,_,hls⟩ := support_left hD
  rcases le_or_gt x l with hxl | hxl
  · have h1 : survival D x = 1 := le_antisymm (below_one hD x) (hls ▸ tail_anti hD hxl)
    rw [revenueCurve,revenueCurve,h1,mul_one]
    exact (mul_le_of_le_one_right hp.1 (below_one hD p)).trans hp.2
  rcases (show 0 ≤ survival D q from ENNReal.toReal_nonneg).eq_or_lt with e | e
  · refine (hmax p hp.1).trans ?_
    rw [revenueCurve, ← e, mul_zero]
    exact mul_nonneg hx ENNReal.toReal_nonneg
  have hxi := inside_tail hD hl hxl (e.trans_le (tail_anti hD h.le))
  have hqi := inside_tail hD hl (hxl.trans h) e
  have hc := good_sign hD hr hxi (interior_subset hqi) h (hmax x hx)
  have hline := global_line hD hr hxi hx hc hp.1
  unfold revenueCurve
  linarith [mul_le_mul_of_nonneg_left (tail_anti hD hp.2) hc]

private lemma integrals (hD : RegularMagnitude D) {E : Measure ℝ} (hE : RegularMagnitude E) :
    relValue D E = (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (deriv (cappedRevenue D) t * survival E t)) ∧
    relValue D E = ∫⁻ t in Set.Ioo 0 (monopolyPrice D),
      ENNReal.ofReal (deriv (revenueCurve D) t * survival E t) := by
  obtain ⟨hm,_,ha,h0,_⟩ := cap_properties D hD
  obtain ⟨f,hf,hr⟩ := hD
  obtain ⟨e,he,_⟩ := hE
  obtain ⟨hq,hfor⟩ := cap_formula hf hr
  have := he.2.1.1
  have hae : ∀ᵐ y ∂E, 0 ≤ y := by simpa [ae_iff,Set.Iio] using he.1
  let g := deriv (cappedRevenue D)
  have hg (x : ℝ) (hx : 0 < x) : 0 ≤ g x := by
    have h : Monotone (fun z => cappedRevenue D (max z 0)) := fun _ _ hab =>
      hm (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _)) (max_le_max hab le_rfl)
    have hloc : cappedRevenue D =ᶠ[𝓝 x] (fun z => cappedRevenue D (max z 0)) := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact congrArg (cappedRevenue D) (max_eq_left (Set.mem_Ioi.mp hz).le).symm
    unfold g
    rw [hloc.deriv_eq]; exact h.deriv_nonneg
  let K (y x : ℝ) := (Set.Ici x).indicator (fun _ => ENNReal.ofReal (g x)) y
  have hk : Measurable (Function.uncurry K) := by
    change Measurable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then ENNReal.ofReal (g p.2) else 0)
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((measurable_deriv _).comp measurable_snd).ennreal_ofReal measurable_const
  have hintegral (y : ℝ) (hy : 0 ≤ y) : ENNReal.ofReal (cappedRevenue D y) =
      ∫⁻ x in Set.Ioi 0, K y x := by
    have h := ha 0 y le_rfl hy
    have heq : (∫ x in Set.Ioc 0 y, g x) = cappedRevenue D y := by
      rw [← intervalIntegral.integral_of_le hy]
      exact h.integral_deriv_eq_sub.trans (by rw [h0,sub_zero])
    have eq (x : ℝ) : K y x = (Set.Iic y).indicator (fun x => ENNReal.ofReal (g x)) x := by
      simp [K,Set.indicator]
    simp_rw [eq]
    rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,Set.inter_comm,
      Set.Ioi_inter_Iic,← heq,ofReal_integral_eq_lintegral_ofReal h.intervalIntegrable_deriv.1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hg x hx.1)]
  have heq : relValue D E = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t * survival E t) := by
    rw [relValue,lintegral_congr_ae (hae.mono fun y hy => hintegral y hy),
      lintegral_lintegral_swap hk.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show (∫⁻ y,K y t ∂E) = ENNReal.ofReal (g t) * E (Set.Ici t) from
      lintegral_indicator_const measurableSet_Ici _, ENNReal.ofReal_mul (hg t ht),
      survival, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨heq, heq.trans ?_⟩
  have hrzero : (∫⁻ t in Set.Ioi (monopolyPrice D), ENNReal.ofReal (g t * survival E t)) = 0 := by
    have hz (t : ℝ) (ht : monopolyPrice D < t) : g t = 0 := by
      have he : cappedRevenue D =ᶠ[𝓝 t] fun _ => revenueCurve D (monopolyPrice D) := by
        filter_upwards [Ioi_mem_nhds ht] with x hx
        exact (hfor x (hq.trans (Set.mem_Ioi.mp hx).le)).trans
          (congrArg _ (min_eq_right (Set.mem_Ioi.mp hx).le))
      exact he.deriv_eq.trans (deriv_const _ _)
    have hi : (∫⁻ t in Set.Ioi (monopolyPrice D), ENNReal.ofReal (g t * survival E t)) =
        ∫⁻ _t in Set.Ioi (monopolyPrice D), (0:ℝ≥0∞) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp [hz t ht]
    simpa using hi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hq,lintegral_union measurableSet_Ioi
    (Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy), hrzero,add_zero,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=0) (b:=monopolyPrice D))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have he : cappedRevenue D =ᶠ[𝓝 t] revenueCurve D := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [hfor x hx.1.le,min_eq_left hx.2.le]
  change ENNReal.ofReal (deriv (cappedRevenue D) t * survival E t) = _
  rw [he.deriv_eq]

private def tariff (b : Bool) (q : ℝ) (v : Values (Fin 2)) : ℝ := min (if b then -v 1 else v 0) q

private def buys (b : Bool) (q : ℝ) := {v : Values (Fin 2) | tariff b q v ≤ (if b then v 0 else -v 1)}

private def offer (b : Bool) (q : ℝ) : DirectMechanism (Fin 2) := by
  classical
  exact ⟨fun v => if v ∈ buys b q then vec 1 0 else if b then 0 else 1,
    (buys b q).indicator (tariff b q)⟩

private lemma tariff_meas (b : Bool) (q : ℝ) : Measurable (tariff b q) := by
  unfold tariff; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma buys_meas (b : Bool) (q : ℝ) : MeasurableSet (buys b q) := by
  apply measurableSet_le (tariff_meas _ _)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma feasible_offer (b : Bool) (q : ℝ) (hq : 0 ≤ q) : SliceRelaxedOn b (offer b q) := by
  classical
  have hp (v : Values (Fin 2)) (hv : v ∈ quadrant) :
      0 ≤ tariff b q v ∧ tariff b q v ≤ (if b then -v 1 else v 0) := by
    refine ⟨le_min ?_ hq,min_le_left _ _⟩
    split; exact neg_nonneg.mpr hv.2; exact hv.1
  have util (v z : Values (Fin 2)) : dot v ((offer b q).allocation z) - (offer b q).price z =
      if z ∈ buys b q then v 0 - tariff b q z else if b then 0 else v 0+v 1 := by
    cases b <;> first | (by_cases h : z ∈ buys true q <;> simp [offer,h,vec,dot,Fin.sum_univ_two] <;> done) | (by_cases h : z ∈ buys false q <;> simp [offer,h,vec,dot,Fin.sum_univ_two])
  refine ⟨⟨?_,((tariff_meas _ _).indicator (buys_meas _ _)).comp measurable_subtype_coe,?_⟩,?_,?_⟩
  · exact (Measurable.ite (buys_meas b q) measurable_const measurable_const).comp measurable_subtype_coe
  · intro v hv
    refine ⟨?_,?_⟩
    · by_cases h : v ∈ buys b q <;> simp [offer,h,(hp v hv).1]
    · intro i
      by_cases h : v ∈ buys b q
      · fin_cases i <;> norm_num [offer,h,vec]
      · cases b <;> simp [offer] at h ⊢ <;> simp [h]
  · intro v hv w hw h
    have eq : tariff b q w = tariff b q v := by
      cases b <;> simp [sameSlice] at h <;> simp [tariff,h]
    rw [util,util,eq]
    by_cases hw' : w ∈ buys b q <;> by_cases hv' : v ∈ buys b q <;>
      simp only [hw',hv',↓reduceIte] <;> cases b <;>
      simp only [buys,Set.mem_setOf_eq,Bool.false_eq_true,↓reduceIte] at hv' ⊢ <;> grind
  · intro v hv
    rw [util,outside,Fin.sum_univ_two]
    have h := (hp v hv).2
    by_cases hv' : v ∈ buys b q <;> simp only [hv',↓reduceIte] <;> cases b <;>
      simp only [buys,Set.mem_setOf_eq,Bool.false_eq_true,↓reduceIte] at hv' h ⊢ <;> grind

private lemma offer_meas (b : Bool) (q : ℝ) : Measurable (offer b q).price :=
  (tariff_meas _ _).indicator (buys_meas _ _)

private lemma lower_slices (X Y : Measure ℝ) (hX : RegularMagnitude X) (hY : RegularMagnitude Y) :
    relValue X Y ≤ sliceValue true (twoItemLaw X Y) ∧ relValue Y X ≤ sliceValue false (twoItemLaw X Y) := by
  obtain ⟨fx,hx,hrx⟩ := hX
  obtain ⟨fy,hy,hry⟩ := hY
  have := hx.2.1.1
  have := hy.2.1.1
  have hae : ∀ᵐ x ∂X, 0 ≤ x := by simpa [ae_iff,Set.Iio] using hx.1
  have hbe : ∀ᵐ y ∂Y, 0 ≤ y := by simpa [ae_iff,Set.Iio] using hy.1
  obtain ⟨hqx,ex⟩ := cap_formula hx hrx
  obtain ⟨hqy,ey⟩ := cap_formula hy hry
  have hm (b : Bool) (q : ℝ) : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal ((offer b q).price (vec p.1 p.2))) := ((offer_meas b q).comp vec_meas).ennreal_ofReal
  constructor
  · let q := monopolyPrice X
    refine le_iSup_of_le (offer true q) (le_iSup_of_le (feasible_offer true q hqx) ?_)
    rw [revenue,law_vec,lintegral_map (offer_meas _ _).ennreal_ofReal vec_meas,
      lintegral_prod_symm _ (hm _ _).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hbe] with y h
    have he (x : ℝ) : ENNReal.ofReal ((offer true q).price (vec x y)) =
        (Set.Ici (min y q)).indicator (fun _ => ENNReal.ofReal (min y q)) x := by
      by_cases h : min y q ≤ x <;> simp [offer,buys,tariff,vec,Set.indicator,h] <;>
        split_ifs <;> simp_all [min_le_iff]
    change ENNReal.ofReal (cappedRevenue X y) ≤ ∫⁻ x, ENNReal.ofReal ((offer true q).price (vec x y)) ∂X
    simp_rw [he]
    rw [lintegral_indicator_const measurableSet_Ici,ex y h,revenue_enn hx (le_min h hqx)]
  · let q := monopolyPrice Y
    refine le_iSup_of_le (offer false q) (le_iSup_of_le (feasible_offer false q hqy) ?_)
    rw [revenue,law_vec,lintegral_map (offer_meas _ _).ennreal_ofReal vec_meas,
      lintegral_prod _ (hm _ _).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [hae] with x h
    have he (y : ℝ) : ENNReal.ofReal ((offer false q).price (vec x y)) =
        (Set.Ici (min x q)).indicator (fun _ => ENNReal.ofReal (min x q)) y := by
      by_cases h : min x q ≤ y <;> simp [offer,buys,tariff,vec,Set.indicator,h] <;>
        split_ifs <;> simp_all [min_le_iff]
    change ENNReal.ofReal (cappedRevenue Y x) ≤ ∫⁻ y, ENNReal.ofReal ((offer false q).price (vec x y)) ∂Y
    simp_rw [he]
    rw [lintegral_indicator_const measurableSet_Ici,ey x h,revenue_enn hy (le_min h hqy)]

theorem solution (X Y : Measure ℝ)
    (hX : RegularMagnitude X) (hY : RegularMagnitude Y) :
    sliceValue true (twoItemLaw X Y) = relValue X Y ∧
    sliceValue false (twoItemLaw X Y) = relValue Y X ∧
    optRelOn quadrant (twoItemLaw X Y) ≤ min (relValue X Y) (relValue Y X) ∧
    (MonotoneOn (cappedRevenue X) (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) (cappedRevenue X)) ∧
    (MonotoneOn (cappedRevenue Y) (Set.Ici 0) ∧ ConcaveOn ℝ (Set.Ici 0) (cappedRevenue Y)) ∧
    relValue X Y = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (deriv (cappedRevenue X) t * survival Y t) ∧
    relValue Y X = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (deriv (cappedRevenue Y) t * survival X t) ∧
    relValue X Y = ∫⁻ t in Set.Ioo 0 (monopolyPrice X),
      ENNReal.ofReal (deriv (revenueCurve X) t * survival Y t) ∧
    relValue Y X = ∫⁻ t in Set.Ioo 0 (monopolyPrice Y),
      ENNReal.ofReal (deriv (revenueCurve Y) t * survival X t) := by
  obtain ⟨u,v⟩ := upper_slices X Y hX hY
  obtain ⟨a,b⟩ := lower_slices X Y hX hY
  obtain ⟨hm,hc,_⟩ := cap_properties X hX
  obtain ⟨hn,hd,_⟩ := cap_properties Y hY
  obtain ⟨i,j⟩ := integrals hX hY
  obtain ⟨k,l⟩ := integrals hY hX
  refine ⟨le_antisymm u a,le_antisymm v b,?_,⟨hm,hc⟩,⟨hn,hd⟩,i,k,j,l⟩
  refine iSup_le fun m => iSup_le fun h => ?_
  have he (f : Bool) : SliceRelaxedOn f m := ⟨h.1,fun x hx y hy _ => h.2.1 x hx y hy,h.2.2⟩
  have hu (r : Bool) : revenue (twoItemLaw X Y) m ≤ sliceValue r (twoItemLaw X Y) :=
    le_iSup_of_le m (le_iSup_of_le (he r) le_rfl)
  exact le_min ((hu true).trans u) ((hu false).trans v)
