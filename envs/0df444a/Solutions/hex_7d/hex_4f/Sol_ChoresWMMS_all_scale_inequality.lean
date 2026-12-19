-- Prove2me | solution 1 for ChoresWMMS.all_scale_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:11:32.368928+00:00
-- url     : https://prove2.me/submissions/b5e4ab8e-c6ef-4510-9226-0242d3f1e354

import Theorems.hex_88.hex_cf.Thm_ChoresWMMS_pointwise_price_inequality
import Theorems.hex_f7.hex_b3.Thm_ChoresWMMS_log_telescoping_integral
import Theorems.hex_27.hex_30.Thm_ChoresWMMS_scale_change_integral
import Theorems.hex_75.hex_e8.Thm_ChoresWMMS_threshold_profiles

open Finset MeasureTheory Filter Topology Set ChoresWMMS

namespace L47

theorem E_anti {M : Type} [Fintype M] (p : M → ℝ) : Antitone (fun z => ∑ h, max (p h - z) 0) := by
  intro x y hxy
  apply sum_le_sum; intro h _
  exact max_le_max (by linarith) le_rfl

theorem E_cont {M : Type} [Fintype M] (p : M → ℝ) : Continuous (fun z => ∑ h, max (p h - z) 0) := by
  apply continuous_finset_sum; intro h _
  exact (continuous_const.sub continuous_id).max continuous_const

theorem single_tail_integrable (a w : ℝ) :
    IntegrableOn (fun t : ℝ => if t < a then w else 0) (Set.Ioi 0) := by
  have h1 : (fun t : ℝ => if t < a then w else 0) = (Set.Iio a).indicator (fun _ => w) := by
    funext t; simp [Set.indicator, Set.mem_Iio]
  rw [h1, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-- `ofReal a + ofReal b + ofReal c ≤ ofReal r + ofReal (-b)` from `a + b + c ≤ r`. -/
theorem ennreal_split (a b c r : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r) (h : a + b + c ≤ r) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c ≤
      ENNReal.ofReal r + ENNReal.ofReal (-b) := by
  rcases le_or_gt 0 b with hb | hb
  · rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by linarith) hc]
    exact le_trans (ENNReal.ofReal_le_ofReal h) le_self_add
  · rw [ENNReal.ofReal_of_nonpos (le_of_lt hb), add_zero, ← ENNReal.ofReal_add ha hc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end L47

open L47

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ : ℝ) (hρ : 1 < ρ) (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h)
    (ω : ℝ → ℝ) (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (J : ℝ → ENNReal) (hJ : ∀ q, J q = ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t))
    (s : ℝ) (hs : 1 ≤ s) :
    ENNReal.ofReal ((∑ h, p h) * Real.log s) + J s +
        ∫⁻ q in Ioc s ρ, ENNReal.ofReal (1 / q) * J q ≤
      ENNReal.ofReal (s * ∑ i, lam i * w i) + ∫⁻ q in Ioc ρ s, ENNReal.ofReal (1 / q) * J q := by
  set R : ℝ → ℝ := fun t => ∑ i ∈ univ.filter (fun i => t < lam i), w i with hRdef
  obtain ⟨hωmono, hRanti, -, hRint⟩ := threshold_profiles w lam hw hlam ω R hω (fun t => rfl)
  set E : ℝ → ℝ := fun z => ∑ h, max (p h - z) 0 with hEdef
  have hEanti : Antitone E := E_anti p
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  have hω0 : ∀ t, 0 ≤ ω t := by
    intro t; rw [hω t]; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact le_trans (le_of_lt (hw i)) (le_sup' w hi)
    · exact le_refl 0
  have hωle : ∀ t j, lam j ≤ t → w j ≤ ω t := by
    intro t j hj
    have hmem : j ∈ univ.filter fun i => lam i ≤ t := by simp [hj]
    rw [hω t, dif_pos ⟨j, hmem⟩]; exact le_sup' w hmem
  have hRnn : ∀ t, 0 ≤ R t := fun t => sum_nonneg fun i _ => le_of_lt (hw i)
  set D : ℝ → ℝ := fun z => ((univ.filter fun h => z < p h).card : ℝ) with hDdef
  -- pointwise inequality (13), divided by t
  have h13 : ∀ t, 0 < t →
      (E (ρ * (t * ω t)) - E (ρ * ((s * t) * ω (s * t)))) / t
        + (E (s * (t * ω t)) - E (ρ * (t * ω t))) / t
        + s * (t * ω t) * D (s * (t * ω t)) / t ≤ s * R t := by
    intro t ht
    rw [← add_div, ← add_div, div_le_iff₀ ht]
    by_cases hne : (univ.filter fun i => lam i ≤ s * t).Nonempty
    · obtain ⟨a, ha, hamax⟩ := Finset.exists_mem_eq_sup' hne w
      have hωst : ω (s * t) = w a := by rw [hω (s * t), dif_pos hne, hamax]
      have hla : lam a ≤ s * t := (mem_filter.1 ha).2
      have hΩa : ω t ≤ w a := by
        rw [← hωst]; exact hωmono (by nlinarith)
      have key := pointwise_price_inequality w hw c hc hpack ρ hρ lam p hp hdual t (s * t) (ω t)
        (by positivity) (fun j hj => hωle t j hj) a hla hΩa
      have e1 : s * t * ω t = s * (t * ω t) := by ring
      have e2 : ρ * (s * t) * w a = ρ * (s * t * ω (s * t)) := by rw [hωst]; ring
      rw [e1, e2] at key
      simp only [hEdef, hDdef]
      have : s * (t * ω t) * ↑(#{h | s * (t * ω t) < p h}) * 1 = s * (t * ω t) * ↑(#{h | s * (t * ω t) < p h}) := mul_one _
      nlinarith [key]
    · have hωst : ω (s * t) = 0 := by rw [hω (s * t), dif_neg hne]
      have hωt : ω t = 0 := le_antisymm (by rw [← hωst]; exact hωmono (by nlinarith)) (hω0 t)
      rw [hωst, hωt]
      simp only [mul_zero, sub_self, zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (le_of_lt hs0) (hRnn t)) (le_of_lt ht)
  -- the profile Φ' = max (t ω t) 0
  set Φ' : ℝ → ℝ := fun t => max (t * ω t) 0 with hΦ'def
  have hΦ'm : Measurable Φ' := (measurable_id.mul hωmono.measurable).max measurable_const
  have hΦ'nn : ∀ t, 0 ≤ Φ' t := fun t => le_max_right _ _
  have hΦ'eq : ∀ t, 0 < t → Φ' t = t * ω t := fun t ht =>
    max_eq_left (mul_nonneg (le_of_lt ht) (hω0 t))
  -- the function F_ρ and equation (14)
  set f : ℝ → ℝ := fun t => E (ρ * (t * ω t)) with hfdef
  have hΦmono : ∀ x y, 0 < x → x ≤ y → x * ω x ≤ y * ω y := fun x y hx hxy =>
    mul_le_mul hxy (hωmono hxy) (hω0 x) (le_trans (le_of_lt hx) hxy)
  have hfanti : AntitoneOn f (Ioi 0) := by
    intro x hx y _ hxy
    exact hEanti (mul_le_mul_of_nonneg_left (hΦmono x y hx hxy) (le_of_lt hρ0))
  have hE0 : E 0 = ∑ h, p h := by
    simp only [hEdef, sub_zero]; apply sum_congr rfl; intro h _; exact max_eq_left (hp h)
  have hflim : Tendsto f (𝓝[>] 0) (𝓝 (∑ h, p h)) := by
    have hz : Tendsto (fun t => ρ * (t * ω t)) (𝓝[>] 0) (𝓝 0) := by
      have hup : Tendsto (fun t : ℝ => ρ * (t * ω 1)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun t : ℝ => ρ * (t * ω 1)) (𝓝 0) (𝓝 (ρ * (0 * ω 1))) :=
          tendsto_const_nhds.mul (tendsto_id.mul tendsto_const_nhds)
        simpa using this.mono_left nhdsWithin_le_nhds
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_nonneg (le_of_lt hρ0) (mul_nonneg (le_of_lt ht) (hω0 t))
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hωmono (le_of_lt ht.2))
          (le_of_lt ht.1)) (le_of_lt hρ0)
    rw [← hE0]
    exact ((E_cont p).tendsto 0).comp hz
  obtain ⟨i0⟩ := (inferInstance : Nonempty N)
  set T₀ : ℝ := max (∑ i, lam i) 1 + (∑ h, p h) / (ρ * w i0) with hT₀def
  have hPnn : 0 ≤ ∑ h, p h := sum_nonneg fun h _ => hp h
  have hT₀pos : 0 < T₀ := by
    have : 0 ≤ (∑ h, p h) / (ρ * w i0) := div_nonneg hPnn (by have := hw i0; positivity)
    have : 1 ≤ max (∑ i, lam i) 1 := le_max_right _ _
    linarith
  have hfzero : ∀ t, T₀ ≤ t → f t = 0 := by
    intro t ht
    have hlt : ∀ j, lam j ≤ t := by
      intro j
      rw [hT₀def] at ht
      have h1 : lam j ≤ ∑ i, lam i := single_le_sum (fun i _ => hlam i) (mem_univ j)
      have h2 : (∑ i, lam i) ≤ max (∑ i, lam i) 1 := le_max_left _ _
      have h3 : 0 ≤ (∑ h, p h) / (ρ * w i0) := div_nonneg hPnn (by have := hw i0; positivity)
      linarith
    have hωt : w i0 ≤ ω t := hωle t i0 (hlt i0)
    have ht0 : 0 ≤ t := le_trans (le_of_lt hT₀pos) ht
    have hρw : 0 < ρ * w i0 := mul_pos hρ0 (hw i0)
    have hbig : ∑ h, p h ≤ ρ * (t * ω t) := by
      have h1 : (∑ h, p h) / (ρ * w i0) ≤ t := by
        have : 1 ≤ max (∑ i, lam i) 1 := le_max_right _ _
        linarith
      have h2 : ∑ h, p h ≤ t * (ρ * w i0) := (div_le_iff₀ hρw).1 h1
      have h3 := mul_le_mul_of_nonneg_left hωt (mul_nonneg hρ0.le ht0)
      linarith [show ρ * t * ω t = ρ * (t * ω t) by ring, show ρ * t * w i0 = t * (ρ * w i0) by ring]
    simp only [hfdef, hEdef]
    apply sum_eq_zero; intro h _
    have : p h ≤ ∑ h, p h := single_le_sum (fun h _ => hp h) (mem_univ h)
    exact max_eq_right (by linarith)
  obtain ⟨hint14, hval14⟩ := log_telescoping_integral f (∑ h, p h) T₀ s hfanti hflim hT₀pos
    hfzero hs
  have hA : ∫⁻ t in Ioi 0, ENNReal.ofReal ((f t - f (s * t)) / t) =
      ENNReal.ofReal ((∑ h, p h) * Real.log s) := by
    rw [← hval14]
    refine (ofReal_integral_eq_lintegral_ofReal hint14 ?_).symm
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := ht
    have : f (s * t) ≤ f t := hfanti ht (mem_Ioi.2 (by positivity)) (by nlinarith)
    exact div_nonneg (by linarith) (le_of_lt ht0)
  -- the R term
  have hRi : IntegrableOn R (Ioi 0) := by
    have : R = fun t => ∑ i, (if t < lam i then w i else 0) := by
      funext t; simp only [hRdef]; rw [sum_filter]
    rw [this]
    exact integrable_finsetSum _ (fun i _ => single_tail_integrable (lam i) (w i))
  have hRr : ∫⁻ t in Ioi 0, ENNReal.ofReal (s * R t) = ENNReal.ofReal (s * ∑ i, lam i * w i) := by
    rw [← hRint, ← integral_const_mul]
    refine (ofReal_integral_eq_lintegral_ofReal (hRi.const_mul s) ?_).symm
    exact ae_of_all _ (fun t => mul_nonneg (le_of_lt hs0) (hRnn t))
  -- the J term
  have hC : ∫⁻ t in Ioi 0, ENNReal.ofReal (s * (t * ω t) * D (s * (t * ω t)) / t) = J s := by
    rw [hJ s]
  -- inner J with Φ'
  have hJ' : ∀ q, ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * Φ' t * ((univ.filter fun h => q * Φ' t < p h).card : ℝ) / t) = J q := by
    intro q; rw [hJ q]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht; dsimp only; rw [hΦ'eq t ht]
  -- the correction terms via equation (15)
  have hBp : ∫⁻ t in Ioi 0, ENNReal.ofReal ((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t) =
      ∫⁻ q in Ioc s ρ, ENNReal.ofReal (1 / q) * J q := by
    rcases le_or_gt s ρ with hsρ | hsρ
    · have key := scale_change_integral p Φ' hΦ'm hΦ'nn s ρ hs0 hsρ
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun q _ => by rw [hJ' q])] at key
      rw [← key]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht; dsimp only; rw [hΦ'eq t ht]
    · rw [Ioc_eq_empty (not_lt.2 (le_of_lt hsρ)), Measure.restrict_empty, lintegral_zero_measure]
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ENNReal))]
      · simp
      · intro t ht
        apply ENNReal.ofReal_of_nonpos
        have ht0 : 0 < t := ht
        have : E (s * (t * ω t)) ≤ E (ρ * (t * ω t)) :=
          hEanti (mul_le_mul_of_nonneg_right (le_of_lt hsρ) (mul_nonneg (le_of_lt ht0) (hω0 t)))
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt ht0)
  have hBm : ∫⁻ t in Ioi 0, ENNReal.ofReal (-((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t)) =
      ∫⁻ q in Ioc ρ s, ENNReal.ofReal (1 / q) * J q := by
    rcases le_or_gt ρ s with hρs | hρs
    · have key := scale_change_integral p Φ' hΦ'm hΦ'nn ρ s hρ0 hρs
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun q _ => by rw [hJ' q])] at key
      rw [← key]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht; dsimp only; rw [hΦ'eq t ht]; congr 1; simp only [hEdef]; ring
    · rw [Ioc_eq_empty (not_lt.2 (le_of_lt hρs)), Measure.restrict_empty, lintegral_zero_measure]
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ENNReal))]
      · simp
      · intro t ht
        apply ENNReal.ofReal_of_nonpos
        have ht0 : 0 < t := ht
        have : E (ρ * (t * ω t)) ≤ E (s * (t * ω t)) :=
          hEanti (mul_le_mul_of_nonneg_right (le_of_lt hρs) (mul_nonneg (le_of_lt ht0) (hω0 t)))
        rw [neg_nonpos]
        exact div_nonneg (by linarith) (le_of_lt ht0)
  -- assemble
  rw [← hA, ← hC, ← hBp, ← hRr, ← hBm]
  have hRm : Measurable (fun t => ENNReal.ofReal (s * R t)) :=
    (measurable_const.mul hRanti.measurable).ennreal_ofReal
  calc (∫⁻ t in Ioi 0, ENNReal.ofReal ((f t - f (s * t)) / t))
        + (∫⁻ t in Ioi 0, ENNReal.ofReal (s * (t * ω t) * D (s * (t * ω t)) / t))
        + (∫⁻ t in Ioi 0, ENNReal.ofReal ((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t))
      = (∫⁻ t in Ioi 0, ENNReal.ofReal ((f t - f (s * t)) / t))
        + (∫⁻ t in Ioi 0, ENNReal.ofReal ((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t))
        + (∫⁻ t in Ioi 0, ENNReal.ofReal (s * (t * ω t) * D (s * (t * ω t)) / t)) :=
          add_right_comm _ _ _
    _ ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal ((f t - f (s * t)) / t)
          + ENNReal.ofReal ((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t)
          + ENNReal.ofReal (s * (t * ω t) * D (s * (t * ω t)) / t)) := by
        exact le_trans (add_le_add (le_lintegral_add _ _) le_rfl) (le_lintegral_add _ _)
    _ ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal (s * R t)
          + ENNReal.ofReal (-((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t))) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        have ht0 : 0 < t := ht
        have hA0 : 0 ≤ (f t - f (s * t)) / t := by
          have : f (s * t) ≤ f t := hfanti ht (mem_Ioi.2 (by positivity)) (by nlinarith)
          exact div_nonneg (by linarith) (le_of_lt ht0)
        have hC0 : 0 ≤ s * (t * ω t) * D (s * (t * ω t)) / t := by
          have hD0 : 0 ≤ D (s * (t * ω t)) := Nat.cast_nonneg _
          exact div_nonneg (mul_nonneg (mul_nonneg hs0.le (mul_nonneg ht0.le (hω0 t))) hD0) ht0.le
        exact ennreal_split _ _ _ _ hA0 hC0 (mul_nonneg (le_of_lt hs0) (hRnn t)) (h13 t ht0)
    _ = (∫⁻ t in Ioi 0, ENNReal.ofReal (s * R t))
        + ∫⁻ t in Ioi 0, ENNReal.ofReal (-((E (s * (t * ω t)) - E (ρ * (t * ω t))) / t)) :=
        lintegral_add_left hRm _
