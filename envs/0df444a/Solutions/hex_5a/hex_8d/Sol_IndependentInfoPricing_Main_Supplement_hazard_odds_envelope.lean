-- Prove2me | solution 1 for IndependentInfoPricing.Main.Supplement.hazard_odds_envelope
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:53.926459+00:00
-- url     : https://prove2.me/submissions/77e60135-ec49-48be-ab2c-8247b8f6ffa3

import Definitions.hex_a3.hex_e2.Def_IndependentInfoPricing_Main_Supplement_Regularity

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main IndependentInfoPricing.Main.Supplement
open Topology Filter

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

private lemma optimal_interval (hD : MagnitudeScope D f) :
    ∃ q : ℝ, monopolyPrice D ≤ q ∧ 0 < survival D q ∧
      ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q := by
  obtain ⟨q, hq, he, hmax⟩ := optimum hD
  have hq' : monopolyPrice D ≤ q := by
    apply csInf_le (show BddBelow {p : ℝ | 0 ≤ p ∧ scalarRevenue D = ENNReal.ofReal p * D (Set.Ici p)}
      from ⟨0, fun _ hp => hp.1⟩)
    exact ⟨hq, he.trans (revenue_enn hD hq)⟩
  obtain ⟨l, _, hl0, _, hls⟩ := support_left hD
  have h0 : 0 < survival D 0 := by linarith [tail_anti hD hl0]
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < survival D x :=
    ((survival_calculus hD).1.continuousAt.continuousWithinAt.tendsto).eventually (Ioi_mem_nhds h0)
  obtain ⟨x, hs, hx⟩ := (hevent.and self_mem_nhdsWithin).exists
  have hx' : 0 < x := hx
  exact ⟨q, hq', pos_of_mul_pos_right ((mul_pos hx' hs).trans_le (hmax x hx'.le)) hq, hmax⟩

private lemma eta_support (hD : MagnitudeScope D f) {s : ℝ} (he : 0 < eta D f s) :
    s ∈ lawSupport D ∧ 0 ≤ s := by
  have h : s ∈ lawSupport D := by
    by_contra hn
    have hni : s ∉ interior (lawSupport D) := fun h => hn (interior_subset h)
    simp [eta, hni, hn] at he
  obtain ⟨l, _, hl0, hlo, _⟩ := support_left hD
  exact ⟨h, hl0.trans (hlo s h)⟩

private lemma point_real (hD : MagnitudeScope D f) {x : ℝ} (hx : 0 ≤ x)
    (hi : x ∈ interior (lawSupport D)) (hs : 0 < survival D x) :
    pointEta D f x = ENNReal.ofReal (x / (x + reverseVirtual D f x)) := by
  obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 x hi
  have hf := ENNReal.toReal_pos hpos.ne' hfin
  have he : pointEta D f x ≠ ∞ := ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (ENNReal.toReal_pos_iff.mp hs).1.ne'
  rw [← ENNReal.ofReal_toReal he]
  congr 1
  rw [pointEta, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
    reverseVirtual, virtualValue, ← survival, show x + -(x - survival D x / (f x).toReal) =
    survival D x / (f x).toReal by ring, div_div_eq_mul_div]

private lemma sign_up_to (hD : MagnitudeScope D f) (hreg : Regular D f)
    {t q : ℝ} (hti : t ∈ interior (lawSupport D)) (ht : 0 < t) (htq : t ≤ q)
    (hq : q ∈ lawSupport D) (hmax : ∀ y : ℝ, 0 ≤ y → revenueCurve D y ≤ revenueCurve D q) :
    0 ≤ reverseVirtual D f t := by
  rcases htq.eq_or_lt with heq | hlt
  · subst q
    have hm : IsLocalMax (revenueCurve D) t :=
      (show IsMaxOn (revenueCurve D) (Set.Ici 0) t from fun y hy => hmax y hy).isLocalMax
        (Ici_mem_nhds ht)
    have hd : HasDerivAt (revenueCurve D) (1 * survival D t + t * (-(f t).toReal)) t :=
      (hasDerivAt_id' t).mul ((survival_calculus hD).2 t hti)
    obtain ⟨hfin, hpos⟩ := hD.2.1.2.2.2.2.1 t hti
    have hf := ENNReal.toReal_pos hpos.ne' hfin
    rw [reverseVirtual, virtualValue, neg_nonneg, sub_nonpos, le_div_iff₀ hf]
    linarith [hm.hasDerivAt_eq_zero hd]
  exact good_sign hD hreg hti hq hlt (hmax t ht.le)

private lemma eta_compare (hD : MagnitudeScope D f) (hreg : Regular D f)
    {s t : ℝ} (hsi : s ∈ lawSupport D) (hs : 0 ≤ s) (hst : s < t)
    (hti : t ∈ interior (lawSupport D)) (hSt : 0 < survival D t)
    (hc : 0 ≤ reverseVirtual D f t) (hden : 0 < s + reverseVirtual D f t) :
    eta D f s ≤ ENNReal.ofReal (s / (s + reverseVirtual D f t)) := by
  have cmp (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) (hi : x ∈ interior (lawSupport D))
      (hdenx : 0 < x + reverseVirtual D f t) :
      pointEta D f x ≤ ENNReal.ofReal (x / (x + reverseVirtual D f t)) := by
    rw [point_real hD hx hi (hSt.trans_le (tail_anti hD hxt))]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hx hdenx
      (add_le_add_right (neg_le_neg (hreg hi hti hxt)) _))
  rw [eta]
  split_ifs with hi h
  · exact cmp s hs hst.le hi hden
  · have hc' : ContinuousAt (fun x => x / (x + reverseVirtual D f t)) s :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) hden.ne'
    have htend : Tendsto (fun x => ENNReal.ofReal (x / (x + reverseVirtual D f t))) (𝓝[>] s)
        (𝓝 (ENNReal.ofReal (s / (s + reverseVirtual D f t)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc'.continuousWithinAt.tendsto
    refine le_trans (liminf_le_liminf ?_) htend.liminf_eq.le
    filter_upwards [Ioo_mem_nhdsGT hst] with x hx
    exact cmp x (hs.trans hx.1.le) hx.2.le (inside_between hD hsi (interior_subset hti) hx)
      (add_pos_of_pos_of_nonneg (hs.trans_lt hx.1) hc)
  · exact bot_le

private lemma virtual_bound (hD : MagnitudeScope D f) (hreg : Regular D f)
    {s t : ℝ} (hst : s < t) (ht : t ≤ monopolyPrice D) (he : 0 < eta D f s)
    (hfin : eta D f s ≠ ∞) :
    t ∈ interior (lawSupport D) ∧ 0 < survival D t ∧ 0 ≤ reverseVirtual D f t ∧
    reverseVirtual D f t ≤ s * ((1 - etaReal D f s) / etaReal D f s) := by
  obtain ⟨q, hq, hsq, hmax⟩ := optimal_interval hD
  obtain ⟨hsi, hs⟩ := eta_support hD he
  have hst' := hsq.trans_le (tail_anti hD (ht.trans hq))
  have hti := inside_tail hD hsi hst hst'
  have hqi := inside_tail hD hsi (hst.trans_le (ht.trans hq)) hsq
  have hc := sign_up_to hD hreg hti (hs.trans_lt hst) (ht.trans hq) (interior_subset hqi) hmax
  refine ⟨hti, hst', hc, ?_⟩
  have hpos : 0 < etaReal D f s := ENNReal.toReal_pos he.ne' hfin
  rcases (add_nonneg hs hc).eq_or_lt with heq | hden
  · have hs0 : s = 0 := by linarith
    rw [hs0, zero_mul]
    linarith
  have hb : etaReal D f s ≤ s / (s + reverseVirtual D f t) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hs hden.le)
      (eta_compare hD hreg hsi hs hst hti hst' hc hden)
  rw [← mul_div_assoc, le_div_iff₀ hpos]
  linarith [(le_div_iff₀ hden).mp hb]

theorem solution (D : Measure ℝ) (f : ℝ → ℝ≥0∞) (hD : MagnitudeScope D f)
    (hreg : Regular D f) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ monopolyPrice D)
    (hη : 0 < eta D f s) (hηfin : eta D f s ≠ ⊤) :
    1 - etaReal D f t ≤ s / t * ((1 - etaReal D f s) / etaReal D f s) := by
  have hpos : 0 < etaReal D f s := ENNReal.toReal_pos hη.ne' hηfin
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    rw [div_self hs.ne', one_mul, le_div_iff₀ hpos]
    nlinarith [sq_nonneg (1 - etaReal D f s)]
  obtain ⟨hti, hSt, hc, hb⟩ := virtual_bound hD hreg hlt ht hη hηfin
  have ht0 := hs.trans hlt
  have hden := add_pos_of_pos_of_nonneg ht0 hc
  have hform : etaReal D f t = t / (t + reverseVirtual D f t) := by
    rw [etaReal, eta, if_pos hti, point_real hD ht0.le hti hSt,
      ENNReal.toReal_ofReal (div_nonneg ht0.le hden.le)]
  rw [hform, div_mul_eq_mul_div, le_div_iff₀ ht0]
  apply le_trans _ hb
  field_simp
  nlinarith [sq_nonneg (reverseVirtual D f t)]
