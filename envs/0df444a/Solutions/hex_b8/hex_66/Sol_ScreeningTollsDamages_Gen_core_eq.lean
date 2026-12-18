-- Prove2me | solution 1 for ScreeningTollsDamages.Gen.core_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:34:55.570149+00:00
-- url     : https://prove2.me/submissions/db1e6809-9ecd-43e9-a66c-9beb6b201b94

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech


open MeasureTheory Set

namespace ScreeningTollsDamages.CORE

/-- welfare slice identity -/
theorem slice_welfare {L y0 y1 : ℝ} (k : ℝ → ℝ) (hk : Continuous k)
    (h0 : 0 ≤ y0) (h01 : y0 ≤ y1) (h1L : y1 ≤ L) :
    ∫ t in Icc 0 L, k t * (max y1 t - max y0 t) = ∫ y in y0..y1, ∫ t in (0:ℝ)..y, k t := by
  have hL : 0 ≤ L := h0.trans (h01.trans h1L)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun t => k t * (max y1 t - max y0 t)) volume a b :=
    fun a b => (hk.mul ((continuous_const.max continuous_id).sub
      (continuous_const.max continuous_id))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 y0) (hc y0 L),
    ← intervalIntegral.integral_add_adjacent_intervals (hc y0 y1) (hc y1 L)]
  have e1 : ∫ t in (0:ℝ)..y0, k t * (max y1 t - max y0 t) = ∫ t in (0:ℝ)..y0, k t * (y1 - y0) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h0] at ht
    simp only
    rw [max_eq_left (ht.2.trans h01), max_eq_left ht.2]
  have e2 : ∫ t in y0..y1, k t * (max y1 t - max y0 t) = ∫ t in y0..y1, k t * (y1 - t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h01] at ht
    simp only
    rw [max_eq_left ht.2, max_eq_right ht.1]
  have e3 : ∫ t in y1..L, k t * (max y1 t - max y0 t) = ∫ t in y1..L, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h1L] at ht
    simp only
    rw [max_eq_right ht.1, max_eq_right (h01.trans ht.1)]
    ring
  rw [e1, e2, e3, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_mul_const]
  -- integration by parts on the right
  have hu : ∀ x ∈ uIcc y0 y1, HasDerivAt (fun y => ∫ t in (0:ℝ)..y, k t) (k x) x :=
    fun x _ => (hk.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hv : ∀ x ∈ uIcc y0 y1, HasDerivAt (fun y : ℝ => y - y1) (1 : ℝ) x :=
    fun x _ => (hasDerivAt_id x).sub_const y1
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hk.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  simp only [mul_one] at ibp
  rw [ibp]
  have : ∫ x in y0..y1, k x * (x - y1) = - ∫ x in y0..y1, k x * (y1 - x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    ring
  rw [this]
  ring

/-- mass slice, strict threshold -/
theorem slice_mass_lt {L y : ℝ} (hL : 0 ≤ L) (k : ℝ → ℝ) (hy : 0 ≤ y) :
    ∫ t in Icc 0 L, (if t < y then k t else 0) = ∫ t in (0:ℝ)..min y L, k t := by
  have e : (fun t => if t < y then k t else 0) = (Iio y).indicator k := by
    ext t; simp [Set.indicator, mem_Iio]
  rw [e, setIntegral_indicator measurableSet_Iio]
  rcases le_or_gt y L with hyL | hyL
  · have : Icc 0 L ∩ Iio y = Ico 0 y := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by linarith⟩, c⟩
    rw [this, min_eq_left hyL, intervalIntegral.integral_of_le hy, integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
  · have : Icc 0 L ∩ Iio y = Icc 0 L := by
      ext t; simp only [mem_inter_iff, mem_Icc, mem_Iio]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro h; exact ⟨h, by linarith [h.2]⟩
    rw [this, min_eq_right hyL.le, intervalIntegral.integral_of_le hL, integral_Icc_eq_integral_Ioc]

/-- mass slice, weak threshold -/
theorem slice_mass_le {L y : ℝ} (hL : 0 ≤ L) (k : ℝ → ℝ) (hy : 0 ≤ y) :
    ∫ t in Icc 0 L, (if t ≤ y then k t else 0) = ∫ t in (0:ℝ)..min y L, k t := by
  have e : (fun t => if t ≤ y then k t else 0) = (Iic y).indicator k := by
    ext t; simp [Set.indicator, mem_Iic]
  rw [e, setIntegral_indicator measurableSet_Iic]
  have : Icc 0 L ∩ Iic y = Icc 0 (min y L) := by
    ext t; simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  rw [this, intervalIntegral.integral_of_le (le_min hy hL), integral_Icc_eq_integral_Ioc]

/-- Fubini on the square -/
theorem fubini_sq {L : ℝ} (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F (Icc 0 L ×ˢ Icc 0 L)) :
    ∫ p in Icc 0 L ×ˢ Icc 0 L, F p = ∫ a in Icc 0 L, ∫ t in Icc 0 L, F (a, t) := by
  rw [Measure.volume_eq_prod] at hF ⊢
  exact setIntegral_prod F hF

theorem fubini_sq_swap {L : ℝ} (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F (Icc 0 L ×ˢ Icc 0 L)) :
    ∫ p in Icc 0 L ×ˢ Icc 0 L, F p = ∫ t in Icc 0 L, ∫ a in Icc 0 L, F (a, t) := by
  rw [Measure.volume_eq_prod] at hF ⊢
  rw [← setIntegral_prod_swap]
  have hF' : IntegrableOn (fun z : ℝ × ℝ => F z.swap) (Icc 0 L ×ˢ Icc 0 L) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hF ⊢
    exact hF.swap
  exact setIntegral_prod _ hF'

theorem slice_integrable {L : ℝ} (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F (Icc 0 L ×ˢ Icc 0 L)) :
    IntegrableOn (fun a => ∫ t in Icc 0 L, F (a, t)) (Icc 0 L) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF
  exact hF.integral_prod_left

theorem pos_rect {L : ℝ} (F : ℝ × ℝ → ℝ) (hF : IntegrableOn F (Icc 0 L ×ˢ Icc 0 L))
    (h0 : ∀ p ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ F p) {x0 x1 y0 y1 : ℝ} (hx : x0 < x1) (hy : y0 < y1)
    (hsub : Ioo x0 x1 ×ˢ Ioo y0 y1 ⊆ Icc 0 L ×ˢ Icc 0 L)
    (hpos : ∀ p ∈ Ioo x0 x1 ×ˢ Ioo y0 y1, 0 < F p) :
    0 < ∫ p in Icc 0 L ×ˢ Icc 0 L, F p := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hF]
  · have hsub2 : Ioo x0 x1 ×ˢ Ioo y0 y1 ⊆ Function.support F ∩ (Icc 0 L ×ˢ Icc 0 L) :=
      fun p hp => ⟨(hpos p hp).ne', hsub hp⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub2)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (by simpa using hx) (by simpa using hy)
  · exact (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).mpr (Filter.Eventually.of_forall h0)

end ScreeningTollsDamages.CORE

namespace ScreeningTollsDamages.CORE

theorem pos_interval {L x0 x1 : ℝ} (F : ℝ → ℝ) (hF : IntegrableOn F (Icc 0 L))
    (h0 : ∀ a ∈ Ioo 0 L, 0 ≤ F a) (hx : x0 < x1) (hsub : Ioo x0 x1 ⊆ Ioo 0 L)
    (hpos : ∀ a ∈ Ioo x0 x1, 0 < F a) : 0 < ∫ a in Icc 0 L, F a := by
  rw [integral_Icc_eq_integral_Ioo,
    setIntegral_pos_iff_support_of_nonneg_ae _ (hF.mono_set Ioo_subset_Icc_self)]
  · refine lt_of_lt_of_le ?_ (measure_mono (fun a ha => ⟨(hpos a ha).ne', hsub ha⟩ :
      Ioo x0 x1 ⊆ Function.support F ∩ Ioo 0 L))
    rw [Real.volume_Ioo]; simpa using hx
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h0)

theorem mv_eq {L c2 x : ℝ} (hL : 0 ≤ L) (hc2 : 0 ≤ c2) (q : ℝ → ℝ) (hx : 0 ≤ x) :
    ∫ t in Icc 0 L, (if max (t - c2) 0 < x then q t else 0) =
      if 0 < x then ∫ t in (0:ℝ)..min (c2 + x) L, q t else 0 := by
  split_ifs with hx'
  · rw [← slice_mass_lt hL q (by linarith)]
    have e : ∀ t, (max (t - c2) 0 < x ↔ t < c2 + x) := fun t => by
      rw [max_lt_iff]; constructor
      · intro h; linarith [h.1]
      · intro h; exact ⟨by linarith, hx'⟩
    simp only [e]
  · have : x = 0 := le_antisymm (not_lt.mp hx') hx
    have e : ∀ t, ¬ (max (t - c2) 0 < x) := fun t => by rw [this]; exact not_lt.mpr (le_max_right _ _)
    simp [e]

theorem ms_eq {L c1 c2 a : ℝ} (hL : 0 ≤ L) (hc2 : 0 ≤ c2) (q : ℝ → ℝ) :
    ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then q t else 0) =
      if c1 < a then ∫ t in (0:ℝ)..min (c2 + max (a - c1) 0) L, q t else 0 := by
  split_ifs with ha
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ a - c1), ← slice_mass_le hL q (by linarith)]
    have e : ∀ t, (t - c2 ≤ a - c1 ↔ t ≤ c2 + (a - c1)) := fun t => by
      constructor <;> intro h <;> linarith
    simp only [ha, true_and, e]
  · simp [ha]

theorem w_diff {L c2 x y : ℝ} (k : ℝ → ℝ) (hk : Continuous k) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in Icc 0 L, k t * max x (max (t - c2) 0)) - ∫ t in Icc 0 L, k t * max y (max (t - c2) 0) =
      ∫ t in Icc 0 L, k t * (max (c2 + x) t - max (c2 + y) t) := by
  have hc : ∀ z : ℝ, Continuous (fun t => k t * max z (max (t - c2) 0)) := fun z =>
    hk.mul (continuous_const.max ((continuous_id.sub continuous_const).max continuous_const))
  rw [← integral_sub ((hc x).integrableOn_Icc (μ := volume) (a := 0) (b := L)) ((hc y).integrableOn_Icc (μ := volume) (a := 0) (b := L))]
  refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  have e : ∀ z, 0 ≤ z → max z (max (t - c2) 0) = max (c2 + z) t - c2 := by
    intro z hz
    simp only [max_def]
    split_ifs <;> linarith
  rw [e x hx, e y hy]; ring

/-- slice comparison, upper bound -/
theorem slice_le {L y0 y1 ρ : ℝ} (k q : ℝ → ℝ) (hk : Continuous k) (hq : Continuous q)
    (h0 : 0 ≤ y0) (h01 : y0 ≤ y1) (h1L : y1 ≤ L)
    (hpt : ∀ y ∈ Ioo y0 y1, ∫ t in (0:ℝ)..y, k t ≤ ρ * q y) :
    ∫ t in Icc 0 L, k t * (max y1 t - max y0 t) ≤
      ρ * ((∫ t in (0:ℝ)..y1, q t) - ∫ t in (0:ℝ)..y0, q t) := by
  rw [slice_welfare k hk h0 h01 h1L, intervalIntegral.integral_interval_sub_left
    (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo h01
    ((intervalIntegral.continuous_primitive (fun a b => hk.intervalIntegrable a b) 0).intervalIntegrable _ _)
    ((continuous_const.mul hq).intervalIntegrable _ _) hpt

/-- slice comparison, lower bound -/
theorem slice_ge {L y0 y1 ρ : ℝ} (k q : ℝ → ℝ) (hk : Continuous k) (hq : Continuous q)
    (h0 : 0 ≤ y0) (h01 : y0 ≤ y1) (h1L : y1 ≤ L)
    (hpt : ∀ y ∈ Ioo y0 y1, ρ * q y ≤ ∫ t in (0:ℝ)..y, k t) :
    ρ * ((∫ t in (0:ℝ)..y1, q t) - ∫ t in (0:ℝ)..y0, q t) ≤
      ∫ t in Icc 0 L, k t * (max y1 t - max y0 t) := by
  rw [slice_welfare k hk h0 h01 h1L, intervalIntegral.integral_interval_sub_left
    (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on_of_le_Ioo h01
    ((continuous_const.mul hq).intervalIntegrable _ _)
    ((intervalIntegral.continuous_primitive (fun a b => hk.intervalIntegrable a b) 0).intervalIntegrable _ _) hpt

/-- slice comparison, strict -/
theorem slice_lt {L y0 y1 ρ : ℝ} (k q : ℝ → ℝ) (hk : Continuous k) (hq : Continuous q)
    (h0 : 0 ≤ y0) (h01 : y0 < y1) (h1L : y1 ≤ L)
    (hpt : ∀ y ∈ Ioo y0 y1, ∫ t in (0:ℝ)..y, k t < ρ * q y) :
    ∫ t in Icc 0 L, k t * (max y1 t - max y0 t) <
      ρ * ((∫ t in (0:ℝ)..y1, q t) - ∫ t in (0:ℝ)..y0, q t) := by
  rw [slice_welfare k hk h0 h01.le h1L, intervalIntegral.integral_interval_sub_left
    (hq.intervalIntegrable _ _) (hq.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  have hP := intervalIntegral.continuous_primitive (fun a b => hk.intervalIntegrable (μ := volume) a b) (0:ℝ)
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero h01.le
    (hP.intervalIntegrable (μ := volume) _ _) ((continuous_const.mul hq).intervalIntegrable (μ := volume) _ _)
  · have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ y1 := by
      rw [ae_iff]; simp
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with y hy hy'
    exact (hpt y ⟨hy'.1, lt_of_le_of_ne hy'.2 hy⟩).le
  · rw [Measure.restrict_apply' measurableSet_Ioc]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (fun y hy => ⟨hpt y hy, Ioo_subset_Ioc_self hy⟩ :
      Ioo y0 y1 ⊆ {x | (∫ t in (0:ℝ)..x, k t) < ρ * q x} ∩ Ioc y0 y1)))
    rw [Real.volume_Ioo]; simpa using h01

end ScreeningTollsDamages.CORE


open MeasureTheory Set

namespace ScreeningTollsDamages.CORE

theorem G_mono {L y y' : ℝ} (q : ℝ → ℝ) (hq : Continuous q) (hq0 : ∀ t ∈ Icc 0 L, 0 ≤ q t)
    (h0 : 0 ≤ y') (hyy : y' ≤ y) (hyL : y ≤ L) :
    ∫ t in (0:ℝ)..y', q t ≤ ∫ t in (0:ℝ)..y, q t := by
  have := intervalIntegral.integral_interval_sub_left (hq.intervalIntegrable (μ := volume) 0 y)
    (hq.intervalIntegrable 0 y')
  have h2 : 0 ≤ ∫ t in y'..y, q t :=
    intervalIntegral.integral_nonneg hyy (fun t ht => hq0 t ⟨h0.trans ht.1, ht.2.trans hyL⟩)
  linarith

theorem G_nonneg {L y : ℝ} (q : ℝ → ℝ) (hq0 : ∀ t ∈ Icc 0 L, 0 ≤ q t) (h0 : 0 ≤ y) (hyL : y ≤ L) :
    0 ≤ ∫ t in (0:ℝ)..y, q t :=
  intervalIntegral.integral_nonneg h0 (fun t ht => hq0 t ⟨ht.1, ht.2.trans hyL⟩)

theorem G_pos {L y : ℝ} (q : ℝ → ℝ) (hq : Continuous q) (hqp : ∀ t ∈ Ioo 0 L, 0 < q t)
    (h0 : 0 < y) (hyL : y ≤ L) : 0 < ∫ t in (0:ℝ)..y, q t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hq.intervalIntegrable _ _)
    (fun t ht => hqp t ⟨ht.1, ht.2.trans_le hyL⟩) h0

theorem md_nonneg {L c1 c2 a x : ℝ} (hL : 0 < L) (q : ℝ → ℝ) (hq : Continuous q)
    (hq0 : ∀ t ∈ Icc 0 L, 0 ≤ q t) (hc2 : 0 ≤ c2) (hx0 : 0 ≤ x)
    (hcase : max (a - c1) 0 ≤ x ∨ (0 < x ∧ L ≤ c2 + x)) :
    ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then q t else 0) ≤
      ∫ t in Icc 0 L, (if max (t - c2) 0 < x then q t else 0) := by
  rw [mv_eq hL.le hc2 q hx0, ms_eq hL.le hc2 q]
  have hvs0 : 0 ≤ max (a - c1) 0 := le_max_right _ _
  split_ifs with hca hxp
  · apply G_mono q hq hq0 (le_min (by linarith) hL.le) _ (min_le_right _ _)
    rcases hcase with h | h
    · exact min_le_min_right _ (by linarith)
    · rw [min_eq_right h.2]; exact min_le_right _ _
  · exfalso
    have hx : x = 0 := le_antisymm (not_lt.mp hxp) hx0
    rcases hcase with h | h
    · have : a - c1 ≤ max (a - c1) 0 := le_max_left _ _
      linarith
    · linarith [h.1]
  · exact G_nonneg q hq0 (le_min (by linarith) hL.le) (min_le_right _ _)
  · exact le_rfl

theorem md_pos {L c1 c2 a x : ℝ} (hL : 0 < L) (q : ℝ → ℝ) (hq : Continuous q)
    (hqp : ∀ t ∈ Ioo 0 L, 0 < q t) (hc2 : 0 ≤ c2) (hxp : 0 < x) (hac : a ≤ c1) :
    ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then q t else 0) <
      ∫ t in Icc 0 L, (if max (t - c2) 0 < x then q t else 0) := by
  rw [mv_eq hL.le hc2 q hxp.le, ms_eq hL.le hc2 q, if_pos hxp, if_neg (not_lt.mpr hac)]
  exact G_pos q hq hqp (lt_min (by linarith) hL) (min_le_right _ _)

theorem west_bound {L c1 c2 a x ρ b0 : ℝ} (hL : 0 < L) (k q : ℝ → ℝ) (hk : Continuous k)
    (hq : Continuous q) (hq0 : ∀ t ∈ Icc 0 L, 0 ≤ q t) (hc2 : 0 ≤ c2)
    (hx : max (a - c1) 0 ≤ x) (hxb : c2 + x ≤ b0) (hb0 : b0 < L) (hρ : 0 ≤ ρ)
    (hpt : ∀ y ∈ Ioo 0 L, y ≤ b0 → ∫ t in (0:ℝ)..y, k t ≤ ρ * q y) :
    (∫ t in Icc 0 L, k t * max x (max (t - c2) 0)) -
        ∫ t in Icc 0 L, k t * max (max (a - c1) 0) (max (t - c2) 0) ≤
      ρ * ((∫ t in Icc 0 L, (if max (t - c2) 0 < x then q t else 0)) -
        ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then q t else 0)) := by
  have hvs0 : 0 ≤ max (a - c1) 0 := le_max_right _ _
  have hx0 : 0 ≤ x := hvs0.trans hx
  rw [w_diff k hk hx0 hvs0]
  have h1 := slice_le (L := L) (ρ := ρ) k q hk hq (by linarith : 0 ≤ c2 + max (a - c1) 0)
    (by linarith) (by linarith : c2 + x ≤ L)
    (fun y hy => hpt y ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith [hy.2]))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hρ)
  rw [mv_eq hL.le hc2 q hx0, ms_eq hL.le hc2 q, min_eq_left (by linarith : c2 + x ≤ L),
    min_eq_left (by linarith : c2 + max (a - c1) 0 ≤ L)]
  split_ifs with hxp hca
  · exact le_rfl
  · linarith [G_nonneg q hq0 (by linarith : 0 ≤ c2 + max (a - c1) 0)
      (by linarith : c2 + max (a - c1) 0 ≤ L)]
  · exfalso
    have : a - c1 ≤ max (a - c1) 0 := le_max_left _ _
    linarith [not_lt.mp hxp]
  · have : max (a - c1) 0 = x := le_antisymm hx (by linarith [not_lt.mp hxp])
    rw [this]; simp

theorem east_bound {L c1 c2 a x ρ b0 : ℝ} (hL : 0 < L) (k q : ℝ → ℝ) (hk : Continuous k)
    (hq : Continuous q) (hk0 : ∀ t ∈ Icc 0 L, 0 ≤ k t) (hc2 : 0 ≤ c2)
    (hx : x ≤ max (a - c1) 0) (hxp : 0 < x) (hca : c1 < a) (hxb : b0 ≤ c2 + x)
    (hpt : ∀ y ∈ Ioo 0 L, b0 < y → ρ * q y ≤ ∫ t in (0:ℝ)..y, k t) :
    (∫ t in Icc 0 L, k t * max x (max (t - c2) 0)) -
        ∫ t in Icc 0 L, k t * max (max (a - c1) 0) (max (t - c2) 0) ≤
      ρ * ((∫ t in Icc 0 L, (if max (t - c2) 0 < x then q t else 0)) -
        ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then q t else 0)) := by
  have hvs0 : 0 ≤ max (a - c1) 0 := le_max_right _ _
  rw [w_diff k hk hxp.le hvs0, mv_eq hL.le hc2 q hxp.le, ms_eq hL.le hc2 q, if_pos hxp, if_pos hca]
  by_cases hyl : L ≤ c2 + x
  · rw [min_eq_right hyl, min_eq_right (by linarith : L ≤ c2 + max (a - c1) 0), sub_self, mul_zero]
    apply setIntegral_nonpos measurableSet_Icc
    intro t ht
    rw [max_eq_left (ht.2.trans hyl), max_eq_left (by linarith [ht.2] : t ≤ c2 + max (a - c1) 0)]
    exact mul_nonpos_of_nonneg_of_nonpos (hk0 t ht) (by linarith)
  · push Not at hyl
    rw [min_eq_left hyl.le]
    set yh := min (c2 + max (a - c1) 0) L with hyh
    have hlh : c2 + x ≤ yh := le_min (by linarith) hyl.le
    have hyhL : yh ≤ L := min_le_right _ _
    have hcont : ∀ y z : ℝ, Continuous (fun t => k t * (max y t - max z t)) := fun y z =>
      hk.mul ((continuous_const.max continuous_id).sub (continuous_const.max continuous_id))
    have hmono : ∫ t in Icc 0 L, k t * (max (c2 + x) t - max (c2 + max (a - c1) 0) t) ≤
        ∫ t in Icc 0 L, k t * (max (c2 + x) t - max yh t) := by
      apply setIntegral_mono_on ((hcont _ _).integrableOn_Icc) ((hcont _ _).integrableOn_Icc)
        measurableSet_Icc
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (hk0 t ht)
      have : max yh t ≤ max (c2 + max (a - c1) 0) t := max_le_max (min_le_left _ _) le_rfl
      linarith
    have eneg : ∫ t in Icc 0 L, k t * (max (c2 + x) t - max yh t) =
        -∫ t in Icc 0 L, k t * (max yh t - max (c2 + x) t) := by
      rw [← integral_neg]; congr 1; ext t; ring
    have h2 := slice_ge (L := L) (ρ := ρ) k q hk hq (by linarith : 0 ≤ c2 + x) hlh hyhL
      (fun y hy => hpt y ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith [hy.1]))
    linarith

theorem west_strict {L c1 c2 a x ρ b0 : ℝ} (hL : 0 < L) (k q : ℝ → ℝ) (hk : Continuous k)
    (hq : Continuous q) (hqp : ∀ t ∈ Ioo 0 L, 0 < q t) (hc2 : 0 ≤ c2)
    (hac : a < c1) (hxp : 0 < x) (hxb : c2 + x ≤ b0) (hb0 : b0 < L)
    (hpt : ∀ y ∈ Ioo 0 L, y ≤ b0 → ∫ t in (0:ℝ)..y, k t ≤ ρ * q y)
    (hstrict : (0 < c2 ∧ 0 < ρ) ∨ (c2 = 0 ∧ ∀ y ∈ Ioo 0 L, y < c2 + x → ∫ t in (0:ℝ)..y, k t < ρ * q y)) :
    (∫ t in Icc 0 L, k t * max x (max (t - c2) 0)) -
        ∫ t in Icc 0 L, k t * max (max (a - c1) 0) (max (t - c2) 0) <
      ρ * ((∫ t in Icc 0 L, (if max (t - c2) 0 < x then q t else 0)) -
        ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then q t else 0)) := by
  have hvs : max (a - c1) 0 = 0 := max_eq_right (by linarith)
  rw [w_diff k hk hxp.le (le_max_right _ _), mv_eq hL.le hc2 q hxp.le, ms_eq hL.le hc2 q, if_pos hxp,
    if_neg (not_lt.mpr hac.le), hvs, add_zero, min_eq_left (by linarith : c2 + x ≤ L), sub_zero]
  rcases hstrict with ⟨hc2p, hρp⟩ | ⟨hc20, hs⟩
  · have h1 := slice_le (L := L) (ρ := ρ) k q hk hq hc2 (by linarith : c2 ≤ c2 + x)
      (by linarith : c2 + x ≤ L)
      (fun y hy => hpt y ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith [hy.2]))
    have hG := G_pos q hq hqp hc2p (by linarith : c2 ≤ L)
    nlinarith [mul_pos hρp hG]
  · have h1 := slice_lt (L := L) (ρ := ρ) k q hk hq hc2 (by linarith : c2 < c2 + x)
      (by linarith : c2 + x ≤ L)
      (fun y hy => hs y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy.2)
    rw [hc20, intervalIntegral.integral_same, sub_zero] at h1
    rw [hc20]; simpa using h1

end ScreeningTollsDamages.CORE


open MeasureTheory Set

namespace ScreeningTollsDamages.CORE

theorem int_ite {L : ℝ} (g : ℝ → ℝ → ℝ) (hgc : Continuous (fun p : ℝ × ℝ => g p.1 p.2))
    (P : ℝ → ℝ → Prop) [∀ a t, Decidable (P a t)] (hS : MeasurableSet {p : ℝ × ℝ | P p.1 p.2}) :
    IntegrableOn (fun a => ∫ t in Icc 0 L, (if P a t then g a t else 0)) (Icc 0 L) := by
  have hF : IntegrableOn ({p : ℝ × ℝ | P p.1 p.2}.indicator (fun p => g p.1 p.2))
      (Icc 0 L ×ˢ Icc 0 L) :=
    (hgc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hS
  have hF' : IntegrableOn (fun p : ℝ × ℝ => if P p.1 p.2 then g p.1 p.2 else 0)
      (Icc 0 L ×ˢ Icc 0 L) := by
    refine hF.congr_fun (fun p _ => ?_) (measurableSet_Icc.prod measurableSet_Icc)
    by_cases hp : P p.1 p.2 <;> simp [Set.indicator_apply, hp]
  exact slice_integrable _ hF'

theorem integ_le {L ρ : ℝ} (Wv Ws Mv Ms : ℝ → ℝ) (hWv : IntegrableOn Wv (Icc 0 L))
    (hWs : IntegrableOn Ws (Icc 0 L)) (hMv : IntegrableOn Mv (Icc 0 L))
    (hMs : IntegrableOn Ms (Icc 0 L)) (hρ : 0 ≤ ρ)
    (hm : ∫ a in Icc 0 L, Mv a ≤ ∫ a in Icc 0 L, Ms a)
    (hpt : ∀ a ∈ Ioo 0 L, Wv a - Ws a ≤ ρ * (Mv a - Ms a)) :
    ∫ a in Icc 0 L, Wv a ≤ ∫ a in Icc 0 L, Ws a := by
  have hA : IntegrableOn (fun a => ρ * (Mv a - Ms a)) (Icc 0 L) := (hMv.sub hMs).const_mul ρ
  have hB : IntegrableOn (fun a => Wv a - Ws a) (Icc 0 L) := hWv.sub hWs
  have h0 : 0 ≤ ∫ a in Icc 0 L, (ρ * (Mv a - Ms a) - (Wv a - Ws a)) := by
    rw [integral_Icc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo (fun a ha => by linarith [hpt a ha])
  rw [integral_sub hA hB, integral_const_mul, integral_sub hMv hMs, integral_sub hWv hWs] at h0
  nlinarith [mul_nonneg hρ (sub_nonneg.mpr hm)]

theorem integ_lt {L ρ : ℝ} (Wv Ws Mv Ms : ℝ → ℝ) (hWv : IntegrableOn Wv (Icc 0 L))
    (hWs : IntegrableOn Ws (Icc 0 L)) (hMv : IntegrableOn Mv (Icc 0 L))
    (hMs : IntegrableOn Ms (Icc 0 L)) (hρ : 0 ≤ ρ)
    (hm : ∫ a in Icc 0 L, Mv a ≤ ∫ a in Icc 0 L, Ms a)
    (hpt : ∀ a ∈ Ioo 0 L, Wv a - Ws a ≤ ρ * (Mv a - Ms a)) {x0 x1 : ℝ} (hx : x0 < x1)
    (hsub : Ioo x0 x1 ⊆ Ioo 0 L) (hlt : ∀ a ∈ Ioo x0 x1, Wv a - Ws a < ρ * (Mv a - Ms a)) :
    ∫ a in Icc 0 L, Wv a < ∫ a in Icc 0 L, Ws a := by
  have hA : IntegrableOn (fun a => ρ * (Mv a - Ms a)) (Icc 0 L) := (hMv.sub hMs).const_mul ρ
  have hB : IntegrableOn (fun a => Wv a - Ws a) (Icc 0 L) := hWv.sub hWs
  have h0 : 0 < ∫ a in Icc 0 L, (ρ * (Mv a - Ms a) - (Wv a - Ws a)) :=
    pos_interval _ (hA.sub hB) (fun a ha => by linarith [hpt a ha]) hx hsub
      (fun a ha => by linarith [hlt a ha])
  rw [integral_sub hA hB, integral_const_mul, integral_sub hMv hMs, integral_sub hWv hWs] at h0
  nlinarith [mul_nonneg hρ (sub_nonneg.mpr hm)]

theorem mass_lt {L : ℝ} (Mv Ms : ℝ → ℝ) (hMv : IntegrableOn Mv (Icc 0 L))
    (hMs : IntegrableOn Ms (Icc 0 L)) (hle : ∀ a ∈ Ioo 0 L, Ms a ≤ Mv a) {x0 x1 : ℝ}
    (hx : x0 < x1) (hsub : Ioo x0 x1 ⊆ Ioo 0 L) (hlt : ∀ a ∈ Ioo x0 x1, Ms a < Mv a) :
    ∫ a in Icc 0 L, Ms a < ∫ a in Icc 0 L, Mv a := by
  have h0 : 0 < ∫ a in Icc 0 L, (Mv a - Ms a) :=
    pos_interval _ (hMv.sub hMs) (fun a ha => by linarith [hle a ha]) hx hsub
      (fun a ha => by linarith [hlt a ha])
  rw [integral_sub hMv hMs] at h0
  linarith

theorem engine {L : ℝ} (hL : 0 < L) (g h : ℝ → ℝ → ℝ)
    (hgc : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) (hhc : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hg0 : ∀ a ∈ Icc 0 L, ∀ t ∈ Icc 0 L, 0 ≤ g a t)
    (hgpos : ∀ a ∈ Ioo 0 L, ∀ t ∈ Ioo 0 L, 0 < g a t)
    (hh0 : ∀ a ∈ Icc 0 L, ∀ t ∈ Icc 0 L, 0 ≤ h a t)
    (hR1 : ∀ o ∈ Ioo 0 L, MonotoneOn (fun w => (∫ t in (0:ℝ)..w, h o t) / g o w) (Ioo 0 L))
    (hR2 : ∀ w ∈ Ioo 0 L, MonotoneOn (fun o => (∫ t in (0:ℝ)..w, h o t) / g o w) (Ioo 0 L))
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (v : ℝ → ℝ) (hvc : Continuous v) (hv0 : v 0 = 0)
    (hvm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → v x ≤ v y ∧ v y - v x ≤ y - x)
    {a1 : ℝ} (ha1 : 0 ≤ a1) (ha1L : a1 < L) (ha1c : a1 < c1) (hva1 : 0 < v a1)
    (hmass : ∫ a in Icc 0 L, ∫ t in Icc 0 L, (if max (t - c2) 0 < v a then g a t else 0) ≤
      ∫ a in Icc 0 L, ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then g a t else 0))
    (P : Prop)
    (hP : P → (∀ a t, h a t = g a t) ∧
      ((∀ o ∈ Ioo 0 L, StrictMonoOn (fun w => (∫ t in (0:ℝ)..w, h o t) / g o w) (Ioo 0 L)) ∨
       (∀ w ∈ Ioo 0 L, 0 < w →
          StrictMonoOn (fun o => (∫ t in (0:ℝ)..w, h o t) / g o w) (Ioo 0 L)))) :
    (∫ a in Icc 0 L, ∫ t in Icc 0 L, h a t * max (v a) (max (t - c2) 0) ≤
      ∫ a in Icc 0 L, ∫ t in Icc 0 L, h a t * max (max (a - c1) 0) (max (t - c2) 0)) ∧
    (P → ∫ a in Icc 0 L, ∫ t in Icc 0 L, h a t * max (v a) (max (t - c2) 0) <
      ∫ a in Icc 0 L, ∫ t in Icc 0 L, h a t * max (max (a - c1) 0) (max (t - c2) 0)) := by
  have hLI : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hv_nn : ∀ x ∈ Icc 0 L, 0 ≤ v x := fun x hx => by
    have := (hvm 0 hLI x hx hx.1).1; rwa [hv0] at this
  have hk : ∀ a, Continuous (h a) := fun a => hhc.comp (continuous_const.prodMk continuous_id)
  have hq : ∀ a, Continuous (g a) := fun a => hgc.comp (continuous_const.prodMk continuous_id)
  have sq := (isCompact_Icc : IsCompact (Icc (0:ℝ) L)).prod (isCompact_Icc : IsCompact (Icc (0:ℝ) L))
  have hWv : IntegrableOn (fun a => ∫ t in Icc 0 L, h a t * max (v a) (max (t - c2) 0))
      (Icc 0 L) :=
    slice_integrable (fun p : ℝ × ℝ => h p.1 p.2 * max (v p.1) (max (p.2 - c2) 0))
      ((hhc.mul ((hvc.comp continuous_fst).max ((continuous_snd.sub continuous_const).max
        continuous_const))).continuousOn.integrableOn_compact sq)
  have hWs : IntegrableOn
      (fun a => ∫ t in Icc 0 L, h a t * max (max (a - c1) 0) (max (t - c2) 0)) (Icc 0 L) :=
    slice_integrable (fun p : ℝ × ℝ => h p.1 p.2 * max (max (p.1 - c1) 0) (max (p.2 - c2) 0))
      ((hhc.mul (((continuous_fst.sub continuous_const).max continuous_const).max
        ((continuous_snd.sub continuous_const).max
        continuous_const))).continuousOn.integrableOn_compact sq)
  have hMv : IntegrableOn
      (fun a => ∫ t in Icc 0 L, (if max (t - c2) 0 < v a then g a t else 0)) (Icc 0 L) :=
    int_ite g hgc (fun a t => max (t - c2) 0 < v a)
      (measurableSet_lt ((continuous_snd.sub continuous_const).max continuous_const).measurable
        (hvc.measurable.comp measurable_fst))
  have hMs : IntegrableOn
      (fun a => ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then g a t else 0)) (Icc 0 L) :=
    int_ite g hgc (fun a t => c1 < a ∧ t - c2 ≤ a - c1)
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le (continuous_snd.sub continuous_const).measurable
          (continuous_fst.sub continuous_const).measurable))
  have hva1I : a1 ∈ Icc 0 L := ⟨ha1, ha1L.le⟩
  have hvpos : ∀ a ∈ Icc 0 L, a1 ≤ a → 0 < v a := fun a ha h1 =>
    lt_of_lt_of_le hva1 (hvm a1 hva1I a ha h1).1
  have mass_contra :
      (∀ a ∈ Ioo 0 L, max (a - c1) 0 ≤ v a ∨ (0 < v a ∧ L ≤ c2 + v a)) → False := by
    intro hall
    have hlt := mass_lt _ _ hMv hMs
      (fun a ha => md_nonneg hL (g a) (hq a) (fun t ht => hg0 a (Ioo_subset_Icc_self ha) t ht) hc2
        (hv_nn a (Ioo_subset_Icc_self ha)) (hall a ha))
      (x0 := a1) (x1 := min c1 L) (lt_min ha1c ha1L)
      (fun a ha => ⟨by linarith [ha.1], lt_of_lt_of_le ha.2 (min_le_right _ _)⟩)
      (fun a ha => md_pos hL (g a) (hq a)
        (fun t ht => hgpos a ⟨by linarith [ha.1], lt_of_lt_of_le ha.2 (min_le_right _ _)⟩ t ht)
        hc2 (hvpos a ⟨by linarith [ha.1], (lt_of_lt_of_le ha.2 (min_le_right _ _)).le⟩ ha.1.le)
        (lt_of_lt_of_le ha.2 (min_le_left _ _)).le)
    linarith
  by_cases hE : ∃ a2 ∈ Icc 0 L, v a2 < max (a2 - c1) 0
  swap
  · push Not at hE
    exact (mass_contra (fun a ha => Or.inl (hE a (Ioo_subset_Icc_self ha)))).elim
  obtain ⟨a2, ha2, hlt2⟩ := hE
  have hc1a2 : c1 < a2 := by
    by_contra hh; push Not at hh
    rw [max_eq_right (by linarith)] at hlt2; linarith [hv_nn a2 ha2]
  have hvs2 : max (a2 - c1) 0 = a2 - c1 := max_eq_left (by linarith)
  rw [hvs2] at hlt2
  have hc1I : c1 ∈ Icc 0 L := ⟨hc1, by linarith [ha2.2]⟩
  obtain ⟨ax, hax, hφ⟩ : ∃ ax ∈ Icc c1 a2, v ax - (ax - c1) = 0 := by
    have hcont : ContinuousOn (fun x => v x - (x - c1)) (Icc c1 a2) :=
      (hvc.sub (continuous_id.sub continuous_const)).continuousOn
    have h0mem : (0:ℝ) ∈ Icc (v a2 - (a2 - c1)) (v c1 - (c1 - c1)) :=
      ⟨by linarith, by simp only [sub_self, sub_zero]; exact hv_nn c1 hc1I⟩
    obtain ⟨ax, hax, hφ⟩ := intermediate_value_Icc' hc1a2.le hcont h0mem
    exact ⟨ax, hax, hφ⟩
  have haxL : ax < L := by
    rcases lt_or_eq_of_le hax.2 with h | h
    · linarith [ha2.2]
    · subst h; linarith
  have haxI : ax ∈ Icc 0 L := ⟨by linarith [hax.1], haxL.le⟩
  have haxO : ax ∈ Ioo 0 L := ⟨by linarith [hax.1], haxL⟩
  have west_v : ∀ a ∈ Icc 0 L, a ≤ ax → max (a - c1) 0 ≤ v a := fun a ha hle => by
    have := (hvm a ha ax haxI hle).2
    exact max_le (by linarith) (hv_nn a ha)
  have east_v : ∀ a ∈ Icc 0 L, ax ≤ a → v a ≤ max (a - c1) 0 := fun a ha hle => by
    have := (hvm ax haxI a ha hle).2
    exact le_trans (by linarith) (le_max_left _ _)
  have hvmono : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b → v a ≤ v b :=
    fun a ha b hb hab => (hvm a ha b hb hab).1
  by_cases hb0L : L ≤ c2 + v ax
  · exfalso
    apply mass_contra
    intro a ha
    have haI := Ioo_subset_Icc_self ha
    rcases le_total a ax with hle | hle
    · exact Or.inl (west_v a haI hle)
    · exact Or.inr ⟨hvpos a haI (by linarith [hax.1]), by linarith [hvmono ax haxI a haI hle]⟩
  push Not at hb0L
  set b0 := c2 + v ax with hb0
  have hb0pos : 0 < b0 := by linarith [hvpos ax haxI (by linarith [hax.1])]
  have hb0O : b0 ∈ Ioo 0 L := ⟨hb0pos, hb0L⟩
  set ρ := (∫ t in (0:ℝ)..b0, h ax t) / g ax b0 with hρdef
  have hgb0 : 0 < g ax b0 := hgpos ax haxO b0 hb0O
  have hρ0 : 0 ≤ ρ :=
    div_nonneg (G_nonneg (h ax) (fun t ht => hh0 ax haxI t ht) hb0pos.le hb0L.le) hgb0.le
  have west_pt : ∀ a ∈ Ioo 0 L, a ≤ ax → ∀ y ∈ Ioo 0 L, y ≤ b0 →
      ∫ t in (0:ℝ)..y, h a t ≤ ρ * g a y := by
    intro a ha hle y hy hyb
    have e1 : (∫ t in (0:ℝ)..y, h a t) / g a y ≤ (∫ t in (0:ℝ)..y, h ax t) / g ax y :=
      hR2 y hy ha haxO hle
    have e2 : (∫ t in (0:ℝ)..y, h ax t) / g ax y ≤ ρ := hR1 ax haxO hy hb0O hyb
    have hg := hgpos a ha y hy
    calc ∫ t in (0:ℝ)..y, h a t = ((∫ t in (0:ℝ)..y, h a t) / g a y) * g a y :=
          (div_mul_cancel₀ _ hg.ne').symm
      _ ≤ ρ * g a y := mul_le_mul_of_nonneg_right (e1.trans e2) hg.le
  have east_pt : ∀ a ∈ Ioo 0 L, ax ≤ a → ∀ y ∈ Ioo 0 L, b0 < y →
      ρ * g a y ≤ ∫ t in (0:ℝ)..y, h a t := by
    intro a ha hle y hy hyb
    have e1 : ρ ≤ (∫ t in (0:ℝ)..y, h ax t) / g ax y := hR1 ax haxO hb0O hy hyb.le
    have e2 : (∫ t in (0:ℝ)..y, h ax t) / g ax y ≤ (∫ t in (0:ℝ)..y, h a t) / g a y :=
      hR2 y hy haxO ha hle
    have hg := hgpos a ha y hy
    calc ρ * g a y ≤ ((∫ t in (0:ℝ)..y, h a t) / g a y) * g a y :=
          mul_le_mul_of_nonneg_right (e1.trans e2) hg.le
      _ = ∫ t in (0:ℝ)..y, h a t := div_mul_cancel₀ _ hg.ne'
  have hpt : ∀ a ∈ Ioo 0 L,
      (∫ t in Icc 0 L, h a t * max (v a) (max (t - c2) 0)) -
        (∫ t in Icc 0 L, h a t * max (max (a - c1) 0) (max (t - c2) 0)) ≤
      ρ * ((∫ t in Icc 0 L, (if max (t - c2) 0 < v a then g a t else 0)) -
        ∫ t in Icc 0 L, (if c1 < a ∧ t - c2 ≤ a - c1 then g a t else 0)) := by
    intro a ha
    have haI := Ioo_subset_Icc_self ha
    rcases le_or_gt a ax with hle | hlt
    · exact west_bound hL (h a) (g a) (hk a) (hq a) (fun t ht => hg0 a haI t ht) hc2
        (west_v a haI hle) (by linarith [hvmono a haI ax haxI hle]) hb0L hρ0 (west_pt a ha hle)
    · exact east_bound hL (h a) (g a) (hk a) (hq a) (fun t ht => hh0 a haI t ht) hc2
        (east_v a haI hlt.le) (hvpos a haI (by linarith [hax.1])) (by linarith [hax.1])
        (by linarith [hvmono ax haxI a haI hlt.le]) (east_pt a ha hlt.le)
  refine ⟨integ_le _ _ _ _ hWv hWs hMv hMs hρ0 hmass hpt, fun hPP => ?_⟩
  obtain ⟨hhg, hstr⟩ := hP hPP
  refine integ_lt _ _ _ _ hWv hWs hMv hMs hρ0 hmass hpt (x0 := a1) (x1 := c1) ha1c
    (fun a ha => ⟨by linarith [ha.1], by linarith [ha.2, hax.1]⟩) ?_
  intro a ha
  have haO : a ∈ Ioo 0 L := ⟨by linarith [ha.1], by linarith [ha.2, hax.1]⟩
  have haI := Ioo_subset_Icc_self haO
  have hle : a ≤ ax := by linarith [ha.2, hax.1]
  have hva : 0 < v a := hvpos a haI ha.1.le
  have hxb : c2 + v a ≤ b0 := by linarith [hvmono a haI ax haxI hle]
  apply west_strict hL (h a) (g a) (hk a) (hq a) (fun t ht => hgpos a haO t ht) hc2 ha.2 hva hxb
    hb0L (west_pt a haO hle)
  rcases eq_or_lt_of_le hc2 with h0 | h0
  · right
    refine ⟨h0.symm, fun y hy hyb => ?_⟩
    have hyb' : y < b0 := lt_of_lt_of_le hyb hxb
    have hg := hgpos a haO y hy
    have hlt : (∫ t in (0:ℝ)..y, h a t) / g a y < ρ := by
      rcases hstr with hs | hs
      · exact lt_of_le_of_lt (hR2 y hy haO haxO hle) (hs ax haxO hy hb0O hyb')
      · exact lt_of_lt_of_le (hs y hy hy.1 haO haxO (by linarith [ha.2, hax.1]))
          (hR1 ax haxO hy hb0O hyb'.le)
    calc ∫ t in (0:ℝ)..y, h a t = ((∫ t in (0:ℝ)..y, h a t) / g a y) * g a y :=
          (div_mul_cancel₀ _ hg.ne').symm
      _ < ρ * g a y := mul_lt_mul_of_pos_right hlt hg
  · left
    refine ⟨h0, div_pos ?_ hgb0⟩
    have : (∫ t in (0:ℝ)..b0, h ax t) = ∫ t in (0:ℝ)..b0, g ax t := by simp only [hhg]
    rw [this]; exact G_pos (g ax) (hq ax) (fun t ht => hgpos ax haxO t ht) hb0pos hb0L.le

end ScreeningTollsDamages.CORE


open MeasureTheory Set

namespace ScreeningTollsDamages.CORE

open ScreeningTollsDamages Mechanism

theorem lip_contOn {L : ℝ} (v : ℝ → ℝ)
    (hvm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → v x ≤ v y ∧ v y - v x ≤ y - x) :
    ContinuousOn v (Icc 0 L) := by
  have : LipschitzOnWith 1 v (Icc 0 L) := LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with hxy | hxy
    · have := hvm x hx y hy hxy
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have := hvm y hy x hx hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith)
  exact this.continuousOn

theorem cut_le {L c : ℝ} (v : ℝ → ℝ) (hv0 : v 0 = 0) (hc : 0 ≤ c)
    (hvm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → v x ≤ v y ∧ v y - v x ≤ y - x)
    (hno : ¬ ∃ a1 ∈ Icc 0 L, a1 < c ∧ 0 < v a1) : ∀ x ∈ Icc 0 L, v x ≤ max (x - c) 0 := by
  intro x hx
  push Not at hno
  rcases lt_or_ge x c with hxc | hxc
  · exact (hno x hx hxc).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rcases eq_or_lt_of_le hc with h0 | h0
    · have := (hvm 0 ⟨le_rfl, hx.1.trans hx.2⟩ x hx hx.1).2
      rw [hv0] at this; linarith [h0]
    · apply le_of_forall_pos_le_add
      intro ε hε
      set z := max 0 (c - ε) with hz
      have hz0 : 0 ≤ z := le_max_left _ _
      have hzc : z < c := max_lt h0 (by linarith)
      have hzI : z ∈ Icc 0 L := ⟨hz0, by linarith [hx.2]⟩
      have h1 := hno z hzI hzc
      have h2 := (hvm z hzI x hx (by linarith)).2
      have h3 : c - ε ≤ z := le_max_right _ _
      linarith

theorem normalize {L c : ℝ} (hL : 0 < L) (v : ℝ → ℝ)
    (hvm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → v x ≤ v y ∧ v y - v x ≤ y - x)
    (h : ∃ a1 ∈ Icc 0 L, a1 < c ∧ 0 < v a1) : ∃ a1, 0 ≤ a1 ∧ a1 < L ∧ a1 < c ∧ 0 < v a1 := by
  obtain ⟨a1, ha1, hc, hv⟩ := h
  rcases lt_or_eq_of_le ha1.2 with hlt | heq
  · exact ⟨a1, ha1.1, hlt, hc, hv⟩
  · subst heq
    refine ⟨max 0 (a1 - v a1 / 2), le_max_left _ _, max_lt hL (by linarith), ?_, ?_⟩
    · exact lt_of_le_of_lt (max_le hL.le (by linarith)) hc
    · have hzI : max 0 (a1 - v a1 / 2) ∈ Icc 0 a1 :=
        ⟨le_max_left _ _, max_le hL.le (by linarith)⟩
      have := (hvm _ hzI a1 ha1 hzI.2).2
      have h3 : a1 - v a1 / 2 ≤ max 0 (a1 - v a1 / 2) := le_max_right _ _
      linarith

theorem tollA_iff (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.A ↔ (cA < q.1 ∧ q.2 - cB ≤ q.1 - cA) := by
  unfold tollChoice
  split_ifs with h1 h2
  · exact ⟨fun _ => ⟨by linarith [h1.1], h1.2⟩, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by simp), fun h => absurd ⟨by linarith [h.1], h.2⟩ h1⟩
  · exact ⟨fun h => absurd h (by simp), fun h => absurd ⟨by linarith [h.1], h.2⟩ h1⟩

theorem tollB_imp (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.B → (cB < q.2 ∧ q.1 - cA < q.2 - cB) := by
  unfold tollChoice
  split_ifs with h1 h2
  · simp
  · intro _; exact ⟨by linarith [h2.1], h2.2⟩
  · simp

theorem dens_ite {L : ℝ} (g gC : ℝ → ℝ → ℝ) (hgC : Continuous (fun p : ℝ × ℝ => gC p.1 p.2))
    (heq : ∀ p ∈ typeSquare L, g p.1 p.2 = gC p.1 p.2) (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (P : ℝ × ℝ → Prop) [DecidablePred P] (hS : MeasurableSet {p | P p}) :
    densityMeasure L g {p | p ∈ typeSquare L ∧ P p} =
      ENNReal.ofReal (∫ p in typeSquare L, if P p then gC p.1 p.2 else 0) := by
  have hT : MeasurableSet (typeSquare L) := measurableSet_Icc.prod measurableSet_Icc
  have hS' : MeasurableSet {p | p ∈ typeSquare L ∧ P p} := hT.inter hS
  have e : (fun p : ℝ × ℝ => if P p then gC p.1 p.2 else 0) =
      {p | P p}.indicator (fun p => gC p.1 p.2) := by
    ext p; by_cases hp : P p <;> simp [hp]
  rw [densityMeasure, withDensity_apply _ hS', Measure.restrict_restrict hS', e,
    setIntegral_indicator hS]
  have hset : {p | p ∈ typeSquare L ∧ P p} ∩ typeSquare L = typeSquare L ∩ {p | P p} := by
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  rw [hset, ofReal_integral_eq_lintegral_ofReal]
  · apply setLIntegral_congr_fun (hT.inter hS)
    intro p hp; simp only; rw [heq p hp.1]
  · exact (hgC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      inter_subset_left
  · exact (ae_restrict_iff' (hT.inter hS)).mpr (Filter.Eventually.of_forall fun p hp => by
      simp only [Pi.zero_apply]; rw [← heq p hp.1]; exact hg0 p hp.1)

theorem ite_integrable {L : ℝ} (gC : ℝ → ℝ → ℝ) (hgC : Continuous (fun p : ℝ × ℝ => gC p.1 p.2))
    (P : ℝ × ℝ → Prop) [DecidablePred P] (hS : MeasurableSet {p | P p}) :
    IntegrableOn (fun p : ℝ × ℝ => if P p then gC p.1 p.2 else 0) (Icc 0 L ×ˢ Icc 0 L) := by
  have e : (fun p : ℝ × ℝ => if P p then gC p.1 p.2 else 0) =
      {p | P p}.indicator (fun p => gC p.1 p.2) := by
    ext p; by_cases hp : P p <;> simp [hp]
  rw [e]
  exact (hgC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).indicator hS

end ScreeningTollsDamages.CORE


open MeasureTheory Set

namespace ScreeningTollsDamages.CORE

open ScreeningTollsDamages Mechanism

theorem core_main {L : ℝ} (hL : 0 < L) (g h : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (hhc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (typeSquare L))
    (hh0 : ∀ p ∈ typeSquare L, 0 ≤ h p.1 p.2)
    (hRA : (∀ o ∈ Set.Ioo 0 L, MonotoneOn (fun w => (∫ t in (0 : ℝ)..w, h t o) / g w o) (Set.Ioo 0 L)) ∧
      (∀ w ∈ Set.Ioo 0 L, MonotoneOn (fun o => (∫ t in (0 : ℝ)..w, h t o) / g w o) (Set.Ioo 0 L)))
    (hRB : (∀ o ∈ Set.Ioo 0 L, MonotoneOn (fun w => (∫ t in (0 : ℝ)..w, h o t) / g o w) (Set.Ioo 0 L)) ∧
      (∀ w ∈ Set.Ioo 0 L, MonotoneOn (fun o => (∫ t in (0 : ℝ)..w, h o t) / g o w) (Set.Ioo 0 L)))
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (UA UB : ℝ → ℝ) (hUA0 : UA 0 = 0) (hUB0 : UB 0 = 0)
    (hUAm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UA x ≤ UA y ∧ UA y - UA x ≤ y - x)
    (hUBm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UB x ≤ UB y ∧ UB y - UB x ≤ y - x)
    (hA : densityMeasure L g {p | p ∈ typeSquare L ∧ UB p.2 < UA p.1} ≤ ENNReal.ofReal sA)
    (hB : densityMeasure L g {p | p ∈ typeSquare L ∧ UA p.1 < UB p.2} ≤ ENNReal.ofReal sB)
    (hP : densityMeasure L g {p | p ∈ typeSquare L ∧ 0 < max (UA p.1) (UB p.2)} ≤
      ENNReal.ofReal (sA + sB))
    (Q : Prop) (hQ : Q → (∀ p ∈ typeSquare L, h p.1 p.2 = g p.1 p.2) ∧
      ((∀ o ∈ Ioo 0 L, StrictMonoOn (fun w => (∫ t in (0:ℝ)..w, h t o) / g w o) (Ioo 0 L)) ∨
       (∀ w ∈ Ioo 0 L, 0 < w → StrictMonoOn (fun o => (∫ t in (0:ℝ)..w, h t o) / g w o) (Ioo 0 L))) ∧
      ((∀ o ∈ Ioo 0 L, StrictMonoOn (fun w => (∫ t in (0:ℝ)..w, h o t) / g o w) (Ioo 0 L)) ∨
       (∀ w ∈ Ioo 0 L, 0 < w → StrictMonoOn (fun o => (∫ t in (0:ℝ)..w, h o t) / g o w) (Ioo 0 L)))) :
    (∫ p in typeSquare L, h p.1 p.2 * max (UA p.1) (UB p.2) ≤
      ∫ p in typeSquare L, h p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0)) ∧
    (Q → ∫ p in typeSquare L, h p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) ≤
      ∫ p in typeSquare L, h p.1 p.2 * max (UA p.1) (UB p.2) →
      (∀ a ∈ Icc 0 L, UA a ≤ max (a - cA) 0) ∧ (∀ b ∈ Icc 0 L, UB b ≤ max (b - cB) 0)) := by
  obtain ⟨hcA, hcB, hmA, hmB⟩ := hmc
  unfold allocMass at hmA hmB
  have hTdef : typeSquare L = Icc 0 L ×ˢ Icc 0 L := rfl
  have hTm : MeasurableSet (typeSquare L) := measurableSet_Icc.prod measurableSet_Icc
  have sq : IsCompact (typeSquare L) := isCompact_Icc.prod isCompact_Icc
  -- clamping
  obtain ⟨cl, hclc, hclI, hclid⟩ : ∃ cl : ℝ → ℝ, Continuous cl ∧ (∀ x, cl x ∈ Icc 0 L) ∧
      ∀ x ∈ Icc 0 L, cl x = x :=
    ⟨fun x => max 0 (min x L), continuous_const.max (continuous_id.min continuous_const),
      fun x => ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩,
      fun x hx => by simp only; rw [min_eq_left hx.2, max_eq_right hx.1]⟩
  have hclmap : Continuous (fun p : ℝ × ℝ => (cl p.1, cl p.2)) :=
    (hclc.comp continuous_fst).prodMk (hclc.comp continuous_snd)
  have hclT : ∀ p : ℝ × ℝ, (cl p.1, cl p.2) ∈ typeSquare L := fun p => ⟨hclI _, hclI _⟩
  obtain ⟨gC, hgCc, hgCd⟩ : ∃ gC : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => gC p.1 p.2) ∧
      ∀ a t, gC a t = g (cl a) (cl t) := ⟨fun a t => g (cl a) (cl t), hgc.comp_continuous hclmap hclT,
        fun _ _ => rfl⟩
  obtain ⟨hC, hhCc, hhCd⟩ : ∃ hC : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => hC p.1 p.2) ∧
      ∀ a t, hC a t = h (cl a) (cl t) := ⟨fun a t => h (cl a) (cl t), hhc.comp_continuous hclmap hclT,
        fun _ _ => rfl⟩
  obtain ⟨vA, hvAc, hvAd⟩ : ∃ vA : ℝ → ℝ, Continuous vA ∧ ∀ x, vA x = UA (cl x) :=
    ⟨fun x => UA (cl x), (lip_contOn UA hUAm).comp_continuous hclc hclI, fun _ => rfl⟩
  obtain ⟨vB, hvBc, hvBd⟩ : ∃ vB : ℝ → ℝ, Continuous vB ∧ ∀ x, vB x = UB (cl x) :=
    ⟨fun x => UB (cl x), (lip_contOn UB hUBm).comp_continuous hclc hclI, fun _ => rfl⟩
  have hgCe : ∀ a ∈ Icc 0 L, ∀ t ∈ Icc 0 L, gC a t = g a t := fun a ha t ht => by
    rw [hgCd, hclid a ha, hclid t ht]
  have hhCe : ∀ a ∈ Icc 0 L, ∀ t ∈ Icc 0 L, hC a t = h a t := fun a ha t ht => by
    rw [hhCd, hclid a ha, hclid t ht]
  have hvAe : ∀ x ∈ Icc 0 L, vA x = UA x := fun x hx => by rw [hvAd, hclid x hx]
  have hvBe : ∀ x ∈ Icc 0 L, vB x = UB x := fun x hx => by rw [hvBd, hclid x hx]
  have hgCeT : ∀ p ∈ typeSquare L, g p.1 p.2 = gC p.1 p.2 := fun p hp => (hgCe _ hp.1 _ hp.2).symm
  have hgC0 : ∀ a ∈ Icc 0 L, ∀ t ∈ Icc 0 L, 0 ≤ gC a t := fun a ha t ht => by
    rw [hgCe a ha t ht]; exact hg0 (a, t) ⟨ha, ht⟩
  have hgCpos : ∀ a ∈ Ioo 0 L, ∀ t ∈ Ioo 0 L, 0 < gC a t := fun a ha t ht => by
    rw [hgCe a (Ioo_subset_Icc_self ha) t (Ioo_subset_Icc_self ht)]; exact hgpos (a, t) ⟨ha, ht⟩
  have hhC0 : ∀ a ∈ Icc 0 L, ∀ t ∈ Icc 0 L, 0 ≤ hC a t := fun a ha t ht => by
    rw [hhCe a ha t ht]; exact hh0 (a, t) ⟨ha, ht⟩
  have hLI : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hvA0 : vA 0 = 0 := by rw [hvAe 0 hLI, hUA0]
  have hvB0 : vB 0 = 0 := by rw [hvBe 0 hLI, hUB0]
  have hvAm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → vA x ≤ vA y ∧ vA y - vA x ≤ y - x :=
    fun x hx y hy hxy => by rw [hvAe x hx, hvAe y hy]; exact hUAm x hx y hy hxy
  have hvBm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → vB x ≤ vB y ∧ vB y - vB x ≤ y - x :=
    fun x hx y hy hxy => by rw [hvBe x hx, hvBe y hy]; exact hUBm x hx y hy hxy
  -- ratios
  have eqB : ∀ o ∈ Ioo 0 L, ∀ w ∈ Ioo 0 L,
      (∫ t in (0:ℝ)..w, hC o t) / gC o w = (∫ t in (0:ℝ)..w, h o t) / g o w := by
    intro o ho w hw
    have hoI := Ioo_subset_Icc_self ho
    rw [hgCe o hoI w (Ioo_subset_Icc_self hw)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hw.1.le] at ht
    exact hhCe o hoI t ⟨ht.1, ht.2.trans hw.2.le⟩
  have eqA : ∀ o ∈ Ioo 0 L, ∀ w ∈ Ioo 0 L,
      (∫ t in (0:ℝ)..w, hC t o) / gC w o = (∫ t in (0:ℝ)..w, h t o) / g w o := by
    intro o ho w hw
    have hoI := Ioo_subset_Icc_self ho
    rw [hgCe w (Ioo_subset_Icc_self hw) o hoI]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hw.1.le] at ht
    exact hhCe t ⟨ht.1, ht.2.trans hw.2.le⟩ o hoI
  have hRB1 : ∀ o ∈ Ioo 0 L, MonotoneOn (fun w => (∫ t in (0:ℝ)..w, hC o t) / gC o w) (Ioo 0 L) := by
    intro o ho x hx y hy hxy
    simp only; rw [eqB o ho x hx, eqB o ho y hy]; exact hRB.1 o ho hx hy hxy
  have hRB2 : ∀ w ∈ Ioo 0 L, MonotoneOn (fun o => (∫ t in (0:ℝ)..w, hC o t) / gC o w) (Ioo 0 L) := by
    intro w hw x hx y hy hxy
    simp only; rw [eqB x hx w hw, eqB y hy w hw]; exact hRB.2 w hw hx hy hxy
  have hRA1 : ∀ o ∈ Ioo 0 L, MonotoneOn (fun w => (∫ t in (0:ℝ)..w, hC t o) / gC w o) (Ioo 0 L) := by
    intro o ho x hx y hy hxy
    simp only; rw [eqA o ho x hx, eqA o ho y hy]; exact hRA.1 o ho hx hy hxy
  have hRA2 : ∀ w ∈ Ioo 0 L, MonotoneOn (fun o => (∫ t in (0:ℝ)..w, hC t o) / gC w o) (Ioo 0 L) := by
    intro w hw x hx y hy hxy
    simp only; rw [eqA x hx w hw, eqA y hy w hw]; exact hRA.2 w hw hx hy hxy
  -- the strictness packages
  have hQB : Q → (∀ a t, hC a t = gC a t) ∧
      ((∀ o ∈ Ioo 0 L, StrictMonoOn (fun w => (∫ t in (0:ℝ)..w, hC o t) / gC o w) (Ioo 0 L)) ∨
       (∀ w ∈ Ioo 0 L, 0 < w →
          StrictMonoOn (fun o => (∫ t in (0:ℝ)..w, hC o t) / gC o w) (Ioo 0 L))) := by
    intro hq
    obtain ⟨hhg, -, hsB⟩ := hQ hq
    refine ⟨fun a t => by rw [hhCd, hgCd]; exact hhg _ (hclT (a, t)), ?_⟩
    rcases hsB with hs | hs
    · left; intro o ho x hx y hy hxy
      simp only; rw [eqB o ho x hx, eqB o ho y hy]; exact hs o ho hx hy hxy
    · right; intro w hw hw0 x hx y hy hxy
      simp only; rw [eqB x hx w hw, eqB y hy w hw]; exact hs w hw hw0 hx hy hxy
  have hQA : Q → (∀ a t, (fun a t => hC t a) a t = (fun a t => gC t a) a t) ∧
      ((∀ o ∈ Ioo 0 L, StrictMonoOn (fun w => (∫ t in (0:ℝ)..w, (fun a t => hC t a) o t) /
          (fun a t => gC t a) o w) (Ioo 0 L)) ∨
       (∀ w ∈ Ioo 0 L, 0 < w →
          StrictMonoOn (fun o => (∫ t in (0:ℝ)..w, (fun a t => hC t a) o t) /
            (fun a t => gC t a) o w) (Ioo 0 L))) := by
    intro hq
    obtain ⟨hhg, hsA, -⟩ := hQ hq
    refine ⟨fun a t => by simp only; rw [hhCd, hgCd]; exact hhg _ (hclT (t, a)), ?_⟩
    rcases hsA with hs | hs
    · left; intro o ho x hx y hy hxy
      simp only; rw [eqA o ho x hx, eqA o ho y hy]; exact hs o ho hx hy hxy
    · right; intro w hw hw0 x hx y hy hxy
      simp only; rw [eqA x hx w hw, eqA y hy w hw]; exact hs w hw hw0 hx hy hxy
  -- welfare integrals in clamped form
  have hcW : Continuous (fun p : ℝ × ℝ => hC p.1 p.2 * max (vA p.1) (vB p.2)) :=
    hhCc.mul ((hvAc.comp continuous_fst).max (hvBc.comp continuous_snd))
  have hcS : Continuous (fun p : ℝ × ℝ =>
      hC p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0)) :=
    hhCc.mul (((continuous_fst.sub continuous_const).max continuous_const).max
      ((continuous_snd.sub continuous_const).max continuous_const))
  have eW : ∫ p in typeSquare L, h p.1 p.2 * max (UA p.1) (UB p.2) =
      ∫ p in typeSquare L, hC p.1 p.2 * max (vA p.1) (vB p.2) := by
    refine setIntegral_congr_fun hTm (fun p hp => ?_)
    rw [hhCe _ hp.1 _ hp.2, hvAe _ hp.1, hvBe _ hp.2]
  have eS : ∫ p in typeSquare L, h p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) =
      ∫ p in typeSquare L, hC p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) := by
    refine setIntegral_congr_fun hTm (fun p hp => ?_)
    rw [hhCe _ hp.1 _ hp.2]
  rw [eW, eS]
  -- mass facts
  have hmono : ∀ (v : ℝ → ℝ), (∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → v x ≤ v y ∧ v y - v x ≤ y - x) →
      ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → v x ≤ v y := fun v hv x hx y hy hxy => (hv x hx y hy hxy).1
  have hY0 : ∀ (P : ℝ × ℝ → Prop) [DecidablePred P],
      0 ≤ ∫ p in typeSquare L, if P p then gC p.1 p.2 else 0 := by
    intro P _
    refine setIntegral_nonneg hTm (fun p hp => ?_)
    split_ifs
    · exact hgC0 _ hp.1 _ hp.2
    · exact le_rfl
  have hTA : densityMeasure L g {q | q ∈ typeSquare L ∧ (tollMech cA cB).good q = some Good.A} =
      densityMeasure L g {p | p ∈ typeSquare L ∧ (cA < p.1 ∧ p.2 - cB ≤ p.1 - cA)} := by
    congr 1; ext q; simp only [mem_ofPred_eq]
    rw [show (tollMech cA cB).good q = tollChoice cA cB q from rfl, tollA_iff]
  have hTB : densityMeasure L g {q | q ∈ typeSquare L ∧ (tollMech cA cB).good q = some Good.B} ≤
      densityMeasure L g {p | p ∈ typeSquare L ∧ (cB < p.2 ∧ p.1 - cA < p.2 - cB)} :=
    measure_mono (fun q hq => ⟨hq.1, tollB_imp cA cB q hq.2⟩)
  have mPA : MeasurableSet {p : ℝ × ℝ | cA < p.1 ∧ p.2 - cB ≤ p.1 - cA} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le (continuous_snd.sub continuous_const).measurable
        (continuous_fst.sub continuous_const).measurable)
  have mPB : MeasurableSet {p : ℝ × ℝ | cB < p.2 ∧ p.1 - cA < p.2 - cB} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (continuous_fst.sub continuous_const).measurable
        (continuous_snd.sub continuous_const).measurable)
  have mPBw : MeasurableSet {p : ℝ × ℝ | cB < p.2 ∧ p.1 - cA ≤ p.2 - cB} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (continuous_fst.sub continuous_const).measurable
        (continuous_snd.sub continuous_const).measurable)
  have intW : IntegrableOn (fun p : ℝ × ℝ => hC p.1 p.2 * max (vA p.1) (vB p.2)) (typeSquare L) :=
    hcW.continuousOn.integrableOn_compact sq
  have intS : IntegrableOn (fun p : ℝ × ℝ =>
      hC p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0)) (typeSquare L) :=
    hcS.continuousOn.integrableOn_compact sq
  have hYA : 0 ≤ ∫ p in typeSquare L, (if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0) :=
    hY0 _
  have hYB : 0 ≤ ∫ p in typeSquare L, (if cB < p.2 ∧ p.1 - cA < p.2 - cB then gC p.1 p.2 else 0) :=
    hY0 _
  have hYBw : 0 ≤ ∫ p in typeSquare L, (if cB < p.2 ∧ p.1 - cA ≤ p.2 - cB then gC p.1 p.2 else 0) :=
    hY0 _
  have eA : densityMeasure L g {p | p ∈ typeSquare L ∧ (cA < p.1 ∧ p.2 - cB ≤ p.1 - cA)} =
      ENNReal.ofReal (∫ p in typeSquare L, if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0) :=
    dens_ite g gC hgCc hgCeT hg0 _ mPA
  have eB : densityMeasure L g {p | p ∈ typeSquare L ∧ (cB < p.2 ∧ p.1 - cA < p.2 - cB)} =
      ENNReal.ofReal (∫ p in typeSquare L, if cB < p.2 ∧ p.1 - cA < p.2 - cB then gC p.1 p.2 else 0) :=
    dens_ite g gC hgCc hgCeT hg0 _ mPB
  have eBw : densityMeasure L g {p | p ∈ typeSquare L ∧ (cB < p.2 ∧ p.1 - cA ≤ p.2 - cB)} =
      ENNReal.ofReal (∫ p in typeSquare L, if cB < p.2 ∧ p.1 - cA ≤ p.2 - cB then gC p.1 p.2 else 0) :=
    dens_ite g gC hgCc hgCeT hg0 _ mPBw
  -- both cutoff violations at once are impossible
  have hboth : (∃ a1 ∈ Icc 0 L, a1 < cA ∧ 0 < UA a1) → (∃ b1 ∈ Icc 0 L, b1 < cB ∧ 0 < UB b1) →
      False := by
    intro h2 h3
    obtain ⟨a1, ha10, ha1L, ha1c, hva1⟩ := normalize hL UA hUAm h2
    obtain ⟨b1, hb10, hb1L, hb1c, hvb1⟩ := normalize hL UB hUBm h3
    have m1 : MeasurableSet {p : ℝ × ℝ | a1 < p.1 ∨ b1 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_lt measurable_const measurable_snd)
    have e1 : densityMeasure L g {p | p ∈ typeSquare L ∧ (a1 < p.1 ∨ b1 < p.2)} =
        ENNReal.ofReal (∫ p in typeSquare L, if a1 < p.1 ∨ b1 < p.2 then gC p.1 p.2 else 0) :=
      dens_ite g gC hgCc hgCeT hg0 _ m1
    have hle : ENNReal.ofReal (∫ p in typeSquare L, if a1 < p.1 ∨ b1 < p.2 then gC p.1 p.2 else 0) ≤
        ENNReal.ofReal ((∫ p in typeSquare L,
            if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0) +
          ∫ p in typeSquare L, if cB < p.2 ∧ p.1 - cA < p.2 - cB then gC p.1 p.2 else 0) := by
      rw [ENNReal.ofReal_add hYA hYB, ← e1, ← eA, ← eB, ← hTA]
      calc densityMeasure L g {p | p ∈ typeSquare L ∧ (a1 < p.1 ∨ b1 < p.2)}
          ≤ densityMeasure L g {p | p ∈ typeSquare L ∧ 0 < max (UA p.1) (UB p.2)} := by
            apply measure_mono
            intro p hp
            refine ⟨hp.1, ?_⟩
            rcases hp.2 with h1 | h1
            · exact lt_max_of_lt_left
                (lt_of_lt_of_le hva1 (hUAm a1 ⟨ha10, ha1L.le⟩ p.1 hp.1.1 h1.le).1)
            · exact lt_max_of_lt_right
                (lt_of_lt_of_le hvb1 (hUBm b1 ⟨hb10, hb1L.le⟩ p.2 hp.1.2 h1.le).1)
        _ ≤ ENNReal.ofReal (sA + sB) := hP
        _ ≤ ENNReal.ofReal sA + ENNReal.ofReal sB := ENNReal.ofReal_add_le
        _ ≤ _ := by rw [← hmA, ← hmB]; exact add_le_add le_rfl hTB
    rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg hYA hYB)] at hle
    have i1 : IntegrableOn (fun p : ℝ × ℝ => if a1 < p.1 ∨ b1 < p.2 then gC p.1 p.2 else 0)
        (Icc 0 L ×ˢ Icc 0 L) := ite_integrable gC hgCc _ m1
    have iA : IntegrableOn (fun p : ℝ × ℝ => if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0)
        (Icc 0 L ×ˢ Icc 0 L) := ite_integrable gC hgCc _ mPA
    have iB : IntegrableOn (fun p : ℝ × ℝ => if cB < p.2 ∧ p.1 - cA < p.2 - cB then gC p.1 p.2 else 0)
        (Icc 0 L ×ˢ Icc 0 L) := ite_integrable gC hgCc _ mPB
    have i1A : IntegrableOn (fun p : ℝ × ℝ => (if a1 < p.1 ∨ b1 < p.2 then gC p.1 p.2 else 0) -
        (if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0)) (Icc 0 L ×ˢ Icc 0 L) := i1.sub iA
    have hnn : ∀ p ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ (if a1 < p.1 ∨ b1 < p.2 then gC p.1 p.2 else 0) -
        (if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0) -
        (if cB < p.2 ∧ p.1 - cA < p.2 - cB then gC p.1 p.2 else 0) := by
      intro p hp
      have hg := hgC0 _ hp.1 _ hp.2
      by_cases hPA : cA < p.1 ∧ p.2 - cB ≤ p.1 - cA
      · have h1 : a1 < p.1 ∨ b1 < p.2 := Or.inl (by linarith [hPA.1])
        have h3 : ¬ (cB < p.2 ∧ p.1 - cA < p.2 - cB) := fun hh => by linarith [hPA.2, hh.2]
        rw [if_pos h1, if_pos hPA, if_neg h3]; linarith
      · by_cases hPB : cB < p.2 ∧ p.1 - cA < p.2 - cB
        · have h1 : a1 < p.1 ∨ b1 < p.2 := Or.inr (by linarith [hPB.1])
          rw [if_pos h1, if_neg hPA, if_pos hPB]; linarith
        · rw [if_neg hPA, if_neg hPB]; split_ifs <;> linarith
    have hgap := pos_rect (L := L) (fun p : ℝ × ℝ =>
        (if a1 < p.1 ∨ b1 < p.2 then gC p.1 p.2 else 0) -
        (if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0) -
        (if cB < p.2 ∧ p.1 - cA < p.2 - cB then gC p.1 p.2 else 0)) (i1A.sub iB) hnn
      (lt_min ha1c ha1L) (lt_min hb1c hb1L)
      (fun p hp => ⟨⟨by linarith [hp.1.1], (hp.1.2.trans_le (min_le_right _ _)).le⟩,
        ⟨by linarith [hp.2.1], (hp.2.2.trans_le (min_le_right _ _)).le⟩⟩)
      (fun p hp => by
        have hx2 : p.1 < cA := hp.1.2.trans_le (min_le_left _ _)
        have hy2 : p.2 < cB := hp.2.2.trans_le (min_le_left _ _)
        have h1 : a1 < p.1 ∨ b1 < p.2 := Or.inl hp.1.1
        have hPA : ¬ (cA < p.1 ∧ p.2 - cB ≤ p.1 - cA) := fun hh => by linarith [hh.1]
        have hPB : ¬ (cB < p.2 ∧ p.1 - cA < p.2 - cB) := fun hh => by linarith [hh.1]
        simp only [if_pos h1, if_neg hPA, if_neg hPB, sub_zero]
        exact hgCpos _ ⟨by linarith [hp.1.1], hp.1.2.trans_le (min_le_right _ _)⟩ _
          ⟨by linarith [hp.2.1], hp.2.2.trans_le (min_le_right _ _)⟩)
    rw [integral_sub i1A iB, integral_sub i1 iA, ← hTdef] at hgap
    linarith
  by_cases h2 : ∃ a1 ∈ Icc 0 L, a1 < cA ∧ 0 < UA a1
  · -- case (ii)
    have h3 : ¬ ∃ b1 ∈ Icc 0 L, b1 < cB ∧ 0 < UB b1 := fun h3 => hboth h2 h3
    have hUBcut := cut_le UB hUB0 hcB hUBm h3
    obtain ⟨a1, ha10, ha1L, ha1c, hva1⟩ := normalize hL UA hUAm h2
    have hva1' : 0 < vA a1 := by rw [hvAe a1 ⟨ha10, ha1L.le⟩]; exact hva1
    have mV : MeasurableSet {p : ℝ × ℝ | max (p.2 - cB) 0 < vA p.1} :=
      measurableSet_lt ((continuous_snd.sub continuous_const).max continuous_const).measurable
        (hvAc.measurable.comp measurable_fst)
    have eV : densityMeasure L g {p | p ∈ typeSquare L ∧ max (p.2 - cB) 0 < vA p.1} =
        ENNReal.ofReal (∫ p in typeSquare L, if max (p.2 - cB) 0 < vA p.1 then gC p.1 p.2 else 0) :=
      dens_ite g gC hgCc hgCeT hg0 _ mV
    have hm : (∫ p in typeSquare L, if max (p.2 - cB) 0 < vA p.1 then gC p.1 p.2 else 0) ≤
        ∫ p in typeSquare L, if cA < p.1 ∧ p.2 - cB ≤ p.1 - cA then gC p.1 p.2 else 0 := by
      rw [← ENNReal.ofReal_le_ofReal_iff hYA, ← eV, ← eA, ← hTA, hmA]
      refine le_trans (measure_mono ?_) hA
      intro p hp
      refine ⟨hp.1, ?_⟩
      rw [← hvAe _ hp.1.1]
      exact lt_of_le_of_lt (hUBcut _ hp.1.2) hp.2
    have hm2 : ∫ a in Icc 0 L, ∫ t in Icc 0 L,
          (if max (t - cB) 0 < vA a then gC a t else 0) ≤
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, (if cA < a ∧ t - cB ≤ a - cA then gC a t else 0) := by
      have e1 := fubini_sq _ (ite_integrable (L := L) gC hgCc _ mV)
      have e2 := fubini_sq _ (ite_integrable (L := L) gC hgCc _ mPA)
      rw [← hTdef] at e1 e2
      rw [e1, e2] at hm
      exact hm
    have E := engine hL gC hC hgCc hhCc hgC0 hgCpos hhC0 hRB1 hRB2 hcA hcB vA hvAc hvA0 hvAm
      ha10 ha1L ha1c hva1' hm2 Q hQB
    have hcT : Continuous (fun p : ℝ × ℝ => hC p.1 p.2 * max (vA p.1) (max (p.2 - cB) 0)) :=
      hhCc.mul ((hvAc.comp continuous_fst).max ((continuous_snd.sub continuous_const).max
        continuous_const))
    have hWle : ∫ p in typeSquare L, hC p.1 p.2 * max (vA p.1) (vB p.2) ≤
        ∫ p in typeSquare L, hC p.1 p.2 * max (vA p.1) (max (p.2 - cB) 0) := by
      apply setIntegral_mono_on intW (hcT.continuousOn.integrableOn_compact sq) hTm
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (hhC0 _ hp.1 _ hp.2)
      exact max_le_max le_rfl (by rw [hvBe _ hp.2]; exact hUBcut _ hp.2)
    have e1 : ∫ p in typeSquare L, hC p.1 p.2 * max (vA p.1) (max (p.2 - cB) 0) =
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC a t * max (vA a) (max (t - cB) 0) := by
      rw [hTdef]; exact fubini_sq _ (hcT.continuousOn.integrableOn_compact sq)
    have e2 : ∫ p in typeSquare L, hC p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) =
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC a t * max (max (a - cA) 0) (max (t - cB) 0) := by
      rw [hTdef]; exact fubini_sq _ intS
    refine ⟨by linarith [E.1], fun hq hSW => ?_⟩
    have := E.2 hq
    linarith
  by_cases h3 : ∃ b1 ∈ Icc 0 L, b1 < cB ∧ 0 < UB b1
  · -- case (iii), symmetric
    have hUAcut := cut_le UA hUA0 hcA hUAm h2
    obtain ⟨b1, hb10, hb1L, hb1c, hvb1⟩ := normalize hL UB hUBm h3
    have hvb1' : 0 < vB b1 := by rw [hvBe b1 ⟨hb10, hb1L.le⟩]; exact hvb1
    have mV : MeasurableSet {p : ℝ × ℝ | max (p.1 - cA) 0 < vB p.2} :=
      measurableSet_lt ((continuous_fst.sub continuous_const).max continuous_const).measurable
        (hvBc.measurable.comp measurable_snd)
    have eV : densityMeasure L g {p | p ∈ typeSquare L ∧ max (p.1 - cA) 0 < vB p.2} =
        ENNReal.ofReal (∫ p in typeSquare L, if max (p.1 - cA) 0 < vB p.2 then gC p.1 p.2 else 0) :=
      dens_ite g gC hgCc hgCeT hg0 _ mV
    have hm : (∫ p in typeSquare L, if max (p.1 - cA) 0 < vB p.2 then gC p.1 p.2 else 0) ≤
        ∫ p in typeSquare L, if cB < p.2 ∧ p.1 - cA ≤ p.2 - cB then gC p.1 p.2 else 0 := by
      rw [← ENNReal.ofReal_le_ofReal_iff hYBw, ← eV, ← eBw]
      refine le_trans (measure_mono ?_) (le_trans hB (le_trans (le_of_eq hmB.symm) ?_))
      · intro p hp
        refine ⟨hp.1, ?_⟩
        rw [← hvBe _ hp.1.2]
        exact lt_of_le_of_lt (hUAcut _ hp.1.1) hp.2
      · refine le_trans hTB (measure_mono ?_)
        intro p hp
        exact ⟨hp.1, hp.2.1, hp.2.2.le⟩
    have hm2 : ∫ a in Icc 0 L, ∫ t in Icc 0 L,
          (if max (t - cA) 0 < vB a then gC t a else 0) ≤
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, (if cB < a ∧ t - cA ≤ a - cB then gC t a else 0) := by
      have e1 := fubini_sq_swap _ (ite_integrable (L := L) gC hgCc _ mV)
      have e2 := fubini_sq_swap _ (ite_integrable (L := L) gC hgCc _ mPBw)
      rw [← hTdef] at e1 e2
      rw [e1, e2] at hm
      exact hm
    have E : (∫ a in Icc 0 L, ∫ t in Icc 0 L, hC t a * max (vB a) (max (t - cA) 0) ≤
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC t a * max (max (a - cB) 0) (max (t - cA) 0)) ∧
        (Q → ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC t a * max (vB a) (max (t - cA) 0) <
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC t a * max (max (a - cB) 0) (max (t - cA) 0)) :=
      engine hL (fun a t => gC t a) (fun a t => hC t a) (hgCc.comp continuous_swap)
        (hhCc.comp continuous_swap) (fun a ha t ht => hgC0 t ht a ha)
        (fun a ha t ht => hgCpos t ht a ha) (fun a ha t ht => hhC0 t ht a ha) hRA1 hRA2 hcB hcA
        vB hvBc hvB0 hvBm hb10 hb1L hb1c hvb1' hm2 Q hQA
    have hcT : Continuous (fun p : ℝ × ℝ => hC p.1 p.2 * max (vB p.2) (max (p.1 - cA) 0)) :=
      hhCc.mul ((hvBc.comp continuous_snd).max ((continuous_fst.sub continuous_const).max
        continuous_const))
    have hcS' : Continuous (fun p : ℝ × ℝ =>
        hC p.1 p.2 * max (max (p.2 - cB) 0) (max (p.1 - cA) 0)) :=
      hhCc.mul (((continuous_snd.sub continuous_const).max continuous_const).max
        ((continuous_fst.sub continuous_const).max continuous_const))
    have hWle : ∫ p in typeSquare L, hC p.1 p.2 * max (vA p.1) (vB p.2) ≤
        ∫ p in typeSquare L, hC p.1 p.2 * max (vB p.2) (max (p.1 - cA) 0) := by
      apply setIntegral_mono_on intW (hcT.continuousOn.integrableOn_compact sq) hTm
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (hhC0 _ hp.1 _ hp.2)
      rw [max_comm (vB p.2)]
      exact max_le_max (by rw [hvAe _ hp.1]; exact hUAcut _ hp.1) le_rfl
    have e1 : ∫ p in typeSquare L, hC p.1 p.2 * max (vB p.2) (max (p.1 - cA) 0) =
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC t a * max (vB a) (max (t - cA) 0) := by
      rw [hTdef]; exact fubini_sq_swap _ (hcT.continuousOn.integrableOn_compact sq)
    have e2 : ∫ p in typeSquare L, hC p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) =
        ∫ a in Icc 0 L, ∫ t in Icc 0 L, hC t a * max (max (a - cB) 0) (max (t - cA) 0) := by
      have : ∫ p in typeSquare L, hC p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) =
          ∫ p in typeSquare L, hC p.1 p.2 * max (max (p.2 - cB) 0) (max (p.1 - cA) 0) := by
        refine setIntegral_congr_fun hTm (fun p _ => ?_)
        simp only [max_comm (max (p.1 - cA) 0)]
      rw [this, hTdef]; exact fubini_sq_swap _ (hcS'.continuousOn.integrableOn_compact sq)
    refine ⟨by linarith [E.1], fun hq hSW => ?_⟩
    have := E.2 hq
    linarith
  · -- case (i)
    have hUAcut := cut_le UA hUA0 hcA hUAm h2
    have hUBcut := cut_le UB hUB0 hcB hUBm h3
    refine ⟨setIntegral_mono_on intW intS hTm (fun p hp => mul_le_mul_of_nonneg_left
      (max_le_max (by rw [hvAe _ hp.1]; exact hUAcut _ hp.1) (by rw [hvBe _ hp.2]; exact hUBcut _ hp.2))
      (hhC0 _ hp.1 _ hp.2)), fun _ _ => ⟨hUAcut, hUBcut⟩⟩

end ScreeningTollsDamages.CORE


open MeasureTheory Set

namespace ScreeningTollsDamages.CORE

open ScreeningTollsDamages Mechanism

theorem gap1 {L c a0 : ℝ} (U : ℝ → ℝ) (hU0 : U 0 = 0) (hc : 0 ≤ c)
    (hUm : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x ≤ y → U x ≤ U y ∧ U y - U x ≤ y - x)
    (ha0 : a0 ∈ Icc 0 L) (h : U a0 < max (a0 - c) 0) :
    ∃ m, c < m ∧ m < L ∧ ∀ a ∈ Ioo m L, U a < a - c := by
  have hU0' : 0 ≤ U a0 := by
    have := (hUm 0 ⟨le_rfl, ha0.1.trans ha0.2⟩ a0 ha0 ha0.1).1; rwa [hU0] at this
  have hmax : max (a0 - c) 0 = a0 - c := by
    rcases le_or_gt (a0 - c) 0 with hh | hh
    · rw [max_eq_right hh] at h; linarith
    · exact max_eq_left hh.le
  rw [hmax] at h
  refine ⟨(U a0 + c + L) / 2, by linarith [ha0.2], by linarith [ha0.2], fun a ha => ?_⟩
  have haI : a ∈ Icc 0 L := ⟨by linarith [ha.1, ha0.2], ha.2.le⟩
  rcases le_total a a0 with hle | hle
  · have := (hUm a haI a0 ha0 hle).1; linarith [ha.1, ha0.2]
  · have := (hUm a0 ha0 a haI hle).2; linarith

theorem core_eq_main {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (hRA : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, g t o) / g w o) (Set.Ioo 0 L))
    (hRB : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, g o t) / g o w) (Set.Ioo 0 L))
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (UA UB : ℝ → ℝ) (hUA0 : UA 0 = 0) (hUB0 : UB 0 = 0)
    (hUAm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UA x ≤ UA y ∧ UA y - UA x ≤ y - x)
    (hUBm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UB x ≤ UB y ∧ UB y - UB x ≤ y - x)
    (hA : densityMeasure L g {p | p ∈ typeSquare L ∧ UB p.2 < UA p.1} ≤ ENNReal.ofReal sA)
    (hB : densityMeasure L g {p | p ∈ typeSquare L ∧ UA p.1 < UB p.2} ≤ ENNReal.ofReal sB)
    (hP : densityMeasure L g {p | p ∈ typeSquare L ∧ 0 < max (UA p.1) (UB p.2)} ≤
      ENNReal.ofReal (sA + sB))
    (heq : ∫ p in typeSquare L, g p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) ≤
      ∫ p in typeSquare L, g p.1 p.2 * max (UA p.1) (UB p.2)) :
    (∀ a ∈ Set.Icc 0 L, UA a = max (a - cA) 0) ∧ (∀ b ∈ Set.Icc 0 L, UB b = max (b - cB) 0) := by
  have hcA := hmc.1
  have hcB := hmc.2.1
  obtain ⟨hRA1, hRA2, hRA3⟩ := hRA
  obtain ⟨hRB1, hRB2, hRB3⟩ := hRB
  have M := core_main hL g g hgc hg0 hgpos hgc hg0 ⟨hRA1, hRA2⟩ ⟨hRB1, hRB2⟩ sA sB cA cB hmc UA UB
    hUA0 hUB0 hUAm hUBm hA hB hP True (fun _ => ⟨fun _ _ => rfl, hRA3, hRB3⟩)
  obtain ⟨hcutA, hcutB⟩ := M.2 trivial heq
  have hTdef : typeSquare L = Icc 0 L ×ˢ Icc 0 L := rfl
  have sq : IsCompact (typeSquare L) := isCompact_Icc.prod isCompact_Icc
  have hUAco := lip_contOn UA hUAm
  have hUBco := lip_contOn UB hUBm
  have cA' : ContinuousOn (fun p : ℝ × ℝ => UA p.1) (typeSquare L) :=
    hUAco.comp continuousOn_fst (fun p hp => hp.1)
  have cB' : ContinuousOn (fun p : ℝ × ℝ => UB p.2) (typeSquare L) :=
    hUBco.comp continuousOn_snd (fun p hp => hp.2)
  have hcontW : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2 * max (UA p.1) (UB p.2)) (typeSquare L) :=
    hgc.mul (ContinuousOn.sup cA' cB')
  have hcontS : ContinuousOn (fun p : ℝ × ℝ =>
      g p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0)) (typeSquare L) :=
    hgc.mul (((continuous_fst.sub continuous_const).max continuous_const).max
      ((continuous_snd.sub continuous_const).max continuous_const)).continuousOn
  have iW := hcontW.integrableOn_compact (μ := volume) sq
  have iS := hcontS.integrableOn_compact (μ := volume) sq
  have key : ∀ x0 x1 y0 y1 : ℝ, x0 < x1 → y0 < y1 →
      Ioo x0 x1 ×ˢ Ioo y0 y1 ⊆ Ioo 0 L ×ˢ Ioo 0 L →
      (∀ p ∈ Ioo x0 x1 ×ˢ Ioo y0 y1,
        max (UA p.1) (UB p.2) < max (max (p.1 - cA) 0) (max (p.2 - cB) 0)) → False := by
    intro x0 x1 y0 y1 hx hy hsub hlt
    have hpos := pos_rect (L := L) (fun p : ℝ × ℝ =>
        g p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) - g p.1 p.2 * max (UA p.1) (UB p.2))
      (iS.sub iW)
      (fun p hp => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (max_le_max (hcutA _ hp.1) (hcutB _ hp.2)) (hg0 p hp))) hx hy
      (fun p hp => ⟨Ioo_subset_Icc_self (hsub hp).1, Ioo_subset_Icc_self (hsub hp).2⟩)
      (fun p hp => sub_pos.mpr (mul_lt_mul_of_pos_left (hlt p hp) (hgpos p (hsub hp))))
    rw [← hTdef, integral_sub iS iW] at hpos
    linarith
  refine ⟨fun a ha => le_antisymm (hcutA a ha) ?_, fun b hb => le_antisymm (hcutB b hb) ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hcm, hmL, hgap⟩ := gap1 UA hUA0 hcA hUAm ha hlt
    refine key m L 0 (min L (cB + (m - cA))) hmL (lt_min hL (by linarith)) ?_ ?_
    · intro p hp
      exact ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩⟩
    · intro p hp
      have h1 := hgap p.1 hp.1
      have hb : p.2 < cB + (m - cA) := hp.2.2.trans_le (min_le_right _ _)
      have h2 : UB p.2 < p.1 - cA :=
        lt_of_le_of_lt (hcutB _ ⟨hp.2.1.le, (hp.2.2.trans_le (min_le_left _ _)).le⟩)
          (max_lt (by linarith [hp.1.1]) (by linarith [hp.1.1]))
      exact lt_of_lt_of_le (max_lt h1 h2) (le_trans (le_max_left (p.1 - cA) 0) (le_max_left _ _))
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hcm, hmL, hgap⟩ := gap1 UB hUB0 hcB hUBm hb hlt
    refine key 0 (min L (cA + (m - cB))) m L (lt_min hL (by linarith)) hmL ?_ ?_
    · intro p hp
      exact ⟨⟨hp.1.1, hp.1.2.trans_le (min_le_left _ _)⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
    · intro p hp
      have h1 := hgap p.2 hp.2
      have h2 : UA p.1 < p.2 - cB :=
        lt_of_le_of_lt (hcutA _ ⟨hp.1.1.le, (hp.1.2.trans_le (min_le_left _ _)).le⟩)
          (max_lt (by linarith [hp.2.1, hp.1.2.trans_le (min_le_right _ _)]) (by linarith [hp.2.1]))
      exact lt_of_lt_of_le (max_lt h2 h1) (le_trans (le_max_left (p.2 - cB) 0) (le_max_right _ _))

end ScreeningTollsDamages.CORE

open ScreeningTollsDamages ScreeningTollsDamages.Mechanism MeasureTheory

theorem solution {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (hRA : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, g t o) / g w o) (Set.Ioo 0 L))
    (hRB : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, g o t) / g o w) (Set.Ioo 0 L))
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (UA UB : ℝ → ℝ) (hUA0 : UA 0 = 0) (hUB0 : UB 0 = 0)
    (hUAc : ConvexOn ℝ (Set.Icc 0 L) UA) (hUBc : ConvexOn ℝ (Set.Icc 0 L) UB)
    (hUAm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UA x ≤ UA y ∧ UA y - UA x ≤ y - x)
    (hUBm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UB x ≤ UB y ∧ UB y - UB x ≤ y - x)
    (hA : densityMeasure L g {p | p ∈ typeSquare L ∧ UB p.2 < UA p.1} ≤ ENNReal.ofReal sA)
    (hB : densityMeasure L g {p | p ∈ typeSquare L ∧ UA p.1 < UB p.2} ≤ ENNReal.ofReal sB)
    (hP : densityMeasure L g {p | p ∈ typeSquare L ∧ 0 < max (UA p.1) (UB p.2)} ≤
      ENNReal.ofReal (sA + sB))
    (heq : ∫ p in typeSquare L, g p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) ≤
      ∫ p in typeSquare L, g p.1 p.2 * max (UA p.1) (UB p.2)) :
    (∀ a ∈ Set.Icc 0 L, UA a = max (a - cA) 0) ∧ (∀ b ∈ Set.Icc 0 L, UB b = max (b - cB) 0) := by
  exact ScreeningTollsDamages.CORE.core_eq_main hL g hgc hg0 hgpos hRA hRB sA sB cA cB hmc
    UA UB hUA0 hUB0 hUAm hUBm hA hB hP heq
