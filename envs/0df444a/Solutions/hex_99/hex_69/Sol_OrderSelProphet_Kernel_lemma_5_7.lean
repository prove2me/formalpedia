-- Prove2me | solution 1 for OrderSelProphet.Kernel.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:52:46.974256+00:00
-- url     : https://prove2.me/submissions/893b427c-efb2-48c7-94e4-dd12e4d5a9a1

import Mathlib
import Definitions.hex_db.hex_fa.Def_OrderSelProphet_Kernel_Coordinates


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace OrderSelProphet.Kernel.L57

variable {lam : ℝ → ℝ}

lemma g_nonneg (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ lam s / (1 - s) :=
  div_nonneg (hv s hs).1 (by linarith [hs.2])

lemma g_le (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {v s : ℝ} (hv1 : v < 1)
    (hs : s ∈ Icc (0 : ℝ) v) : lam s / (1 - s) ≤ 1 / (1 - v) := by
  have h1 : 0 < 1 - v := by linarith
  have h2 : 1 - v ≤ 1 - s := by linarith [hs.2]
  have hl := hv s ⟨hs.1, by linarith [hs.2]⟩
  calc lam s / (1 - s) ≤ 1 / (1 - s) := by gcongr; linarith; exact hl.2
    _ ≤ 1 / (1 - v) := by gcongr

lemma lam_ii (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : IntervalIntegrable lam volume 0 v := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
  rw [uIoc_of_le hv0]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
  have := hv s ⟨hs.1.le, hs.2.trans hv1⟩
  simp [abs_of_nonneg this.1, this.2]

lemma g_ii (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) : IntervalIntegrable (fun s => lam s / (1 - s)) volume 0 v := by
  have hc : ContinuousOn (fun s : ℝ => 1 / (1 - s)) (uIcc 0 v) := by
    rw [uIcc_of_le hv0]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => ne_of_gt (by linarith [hs.2]))
  have := (lam_ii hm hv hv0 hv1.le).mul_continuousOn hc
  convert this using 1
  funext s
  rw [div_eq_mul_one_div]

lemma H_sub (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    hP lam y - hP lam x = ∫ a in x..y, lam a / (1 - a) := by
  unfold hP
  exact intervalIntegral.integral_interval_sub_left (g_ii hm hv (hx.trans hxy) hy)
    (g_ii hm hv hx (hxy.trans_lt hy))

lemma H_zero : hP lam 0 = 0 := by simp [hP]

lemma H_inc_nonneg (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : 0 ≤ hP lam y - hP lam x := by
  rw [H_sub hm hv hx hxy hy]
  exact intervalIntegral.integral_nonneg hxy fun s hs =>
    g_nonneg hv ⟨hx.trans hs.1, by linarith [hs.2]⟩

lemma H_nonneg (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1) : 0 ≤ hP lam y := by
  simpa [H_zero] using H_inc_nonneg hm hv le_rfl hy0 hy

lemma H_inc_le_lip (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    {x y v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ v) (hv1 : v < 1) :
    hP lam y - hP lam x ≤ 1 / (1 - v) * (y - x) := by
  rw [H_sub hm hv hx hxy (hy.trans_lt hv1)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun a => lam a / (1 - a)) (C := 1 / (1 - v)) (fun s hs => by
      rw [uIoc_of_le hxy] at hs
      have h0 := g_nonneg hv (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact g_le hv hv1 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  rw [abs_of_nonneg (by linarith)] at this
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)

lemma H_inc_le_log (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    hP lam y - hP lam x ≤ Real.log ((1 - x) / (1 - y)) := by
  rw [H_sub hm hv hx hxy hy]
  have hcont : ContinuousOn (fun s : ℝ => 1 / (1 - s)) (Icc x y) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => ne_of_gt (by linarith [hs.2]))
  calc ∫ a in x..y, lam a / (1 - a) ≤ ∫ a in x..y, 1 / (1 - a) := by
        refine intervalIntegral.integral_mono_on hxy
          ((g_ii hm hv (hx.trans hxy) hy).mono_set (by
            rw [uIcc_of_le hxy, uIcc_of_le (hx.trans hxy)]; exact Icc_subset_Icc hx le_rfl))
          (by rw [← uIcc_of_le hxy] at hcont; exact hcont.intervalIntegrable) fun s hs => ?_
        have hl := hv s ⟨hx.trans hs.1, by linarith [hs.2]⟩
        have : 0 < 1 - s := by linarith [hs.2]
        gcongr; exact hl.2
    _ = Real.log ((1 - x) / (1 - y)) := by
        rw [intervalIntegral.integral_comp_sub_left (fun t => 1 / t) 1]
        exact integral_one_div_of_pos (by linarith) (by linarith)

lemma xP_nonneg_le (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : xP lam s ≤ xP lam t := by
  unfold xP
  rcases ht.lt_or_eq with ht | rfl
  · rw [if_pos (hst.trans_lt ht), if_pos ht]
    have hl := H_inc_le_log hm hv hs hst ht
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 1 - s := by linarith
    have : Real.exp (hP lam t) ≤ Real.exp (hP lam s) * ((1 - s) / (1 - t)) := by
      rw [← Real.exp_log (div_pos h2 h1), ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have : (1 - t) * Real.exp (hP lam t) ≤ (1 - s) * Real.exp (hP lam s) := by
      calc (1 - t) * Real.exp (hP lam t) ≤ (1 - t) * (Real.exp (hP lam s) * ((1 - s) / (1 - t))) :=
            by gcongr
        _ = (1 - s) * Real.exp (hP lam s) := by field_simp
    linarith
  · simp only [lt_irrefl, if_false]
    split_ifs with h
    · have : 0 ≤ (1 - s) * Real.exp (hP lam s) := mul_nonneg (by linarith) (Real.exp_pos _).le
      linarith
    · exact le_rfl

lemma xP_zero : xP lam 0 = 0 := by simp [xP, H_zero]

lemma xP_nonneg (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ xP lam s := by
  simpa [xP_zero] using xP_nonneg_le hm hv le_rfl hs.1 hs.2

lemma xP_le_one {s : ℝ} (hs : s ≤ 1) : xP lam s ≤ 1 := by
  unfold xP; split_ifs with h
  · have : 0 ≤ (1 - s) * Real.exp (hP lam s) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  · exact le_rfl

lemma exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  have e1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e1p := Real.exp_pos (-a)
  have hb : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(b - a))
  have h3 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [hb]; nlinarith

lemma F_ac (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    AbsolutelyContinuousOnInterval (fun s => Real.exp (-hP lam s)) 0 v := by
  have hc : (0 : ℝ) ≤ 1 / (1 - v) := by have : 0 < 1 - v := by linarith
                                        positivity
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal (1 / (1 - v))) ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [uIcc_of_le hv0] at hx hy
  rw [Real.coe_toNNReal _ hc, Real.dist_eq, Real.dist_eq]
  have key : ∀ x y : ℝ, x ∈ Icc 0 v → y ∈ Icc 0 v → x ≤ y →
      |Real.exp (-hP lam x) - Real.exp (-hP lam y)| ≤ 1 / (1 - v) * |x - y| := by
    intro x y hx hy hxy
    have h0 := H_inc_nonneg hm hv hx.1 hxy (hy.2.trans_lt hv1)
    have h1 := H_inc_le_lip hm hv hx.1 hxy hy.2 hv1
    have h2 := exp_neg_sub_le (H_nonneg hm hv hx.1 (hx.2.trans_lt hv1)) (by linarith : hP lam x ≤ hP lam y)
    have h3 : Real.exp (-hP lam y) ≤ Real.exp (-hP lam x) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  rcases le_total x y with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm x]; exact key y x hy hx h

lemma ftc (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ∫ s in (0 : ℝ)..v, lam s / (1 - s) * Real.exp (-hP lam s) = 1 - Real.exp (-hP lam v) := by
  have hac := (F_ac hm hv hv0 hv1).integral_deriv_eq_sub
  have hd := (g_ii hm hv hv0 hv1).ae_hasDerivAt_integral
  have key : ∫ s in (0 : ℝ)..v, deriv (fun s => Real.exp (-hP lam s)) s =
      ∫ s in (0 : ℝ)..v, -(lam s / (1 - s) * Real.exp (-hP lam s)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd] with x hx hxI
    have hx' := (hx (uIoc_subset_uIcc hxI) 0 left_mem_uIcc).neg.exp
    have e := hx'.deriv
    simp only [Pi.neg_apply] at e
    unfold hP
    rw [e]
    ring
  rw [intervalIntegral.integral_neg, hac] at key
  simp only [H_zero, neg_zero, Real.exp_zero] at key
  linarith

lemma w_ii (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    IntervalIntegrable (fun s => lam s / (1 - s) * Real.exp (-hP lam s)) volume 0 v :=
  (g_ii hm hv hv0 hv1).mul_continuousOn (F_ac hm hv hv0 hv1).continuousOn

lemma w_nonneg (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ lam s / (1 - s) * Real.exp (-hP lam s) :=
  mul_nonneg (g_nonneg hv hs) (Real.exp_pos _).le

lemma w_int (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => lam s / (1 - s) * Real.exp (-hP lam s)) volume 0 1 ∧
      ∫ s in (0 : ℝ)..1, lam s / (1 - s) * Real.exp (-hP lam s) ≤ 1 := by
  set w := fun s => lam s / (1 - s) * Real.exp (-hP lam s) with hw
  set b : ℕ → ℝ := fun i => 1 - 1 / ((i : ℝ) + 1) with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    have : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    simp only [hb]; linarith
  have hb1 : ∀ i, b i < 1 := fun i => by
    have : 0 < 1 / ((i : ℝ) + 1) := by positivity
    simp only [hb]; linarith
  have hbt : Tendsto b atTop (𝓝 1) := by
    rw [hb]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : ∀ i, ∫ s in (0 : ℝ)..b i, w s ≤ 1 := fun i => by
    rw [ftc hm hv (hb0 i) (hb1 i)]; linarith [Real.exp_pos (-hP lam (b i))]
  have hI : IntegrableOn w (Ioc 0 1) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (a := fun _ => (0 : ℝ)) (b := b)
      (I := 1) (l := atTop) (fun i => (w_ii hm hv (hb0 i) (hb1 i)).1) tendsto_const_nhds hbt
      (Eventually.of_forall fun i => ?_)
    have : ∫ x in Ioc 0 (b i), ‖w x‖ = ∫ x in Ioc 0 (b i), w x :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs =>
        Real.norm_of_nonneg (w_nonneg hv ⟨hs.1.le, hs.2.trans (hb1 i).le⟩)
    rw [this, ← intervalIntegral.integral_of_le (hb0 i)]; exact hval i
  have hII : IntervalIntegrable w volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hI
  refine ⟨hII, ?_⟩
  have hcont := intervalIntegral.continuousOn_primitive_interval' hII left_mem_uIcc
  have ht : Tendsto (fun i => ∫ s in (0 : ℝ)..b i, w s) atTop (𝓝 (∫ s in (0 : ℝ)..1, w s)) :=
    (hcont 1 right_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hbt,
      Eventually.of_forall fun i => by rw [uIcc_of_le zero_le_one]; exact ⟨hb0 i, (hb1 i).le⟩⟩)
  exact le_of_tendsto' ht hval

lemma uIoo_sub {a b : ℝ} : uIoo a b ⊆ uIcc a b := Ioo_subset_Icc_self

lemma xP_lt {u : ℝ} (hu1 : u < 1) : xP lam u = 1 - (1 - u) * Real.exp (hP lam u) := by
  simp [xP, hu1]

lemma fu_zero (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    EqOn (fun s => max (xP lam u - xP lam s) 0 * (lam s / (1 - s)) * Real.exp (-hP lam s))
      (fun _ => 0) (uIcc u 1) := by
  intro s hs
  rw [uIcc_of_le hu1.le] at hs
  have := xP_nonneg_le hm hv hu0 hs.1 hs.2
  simp [max_eq_right (by linarith : xP lam u - xP lam s ≤ 0)]

lemma fu_left (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    EqOn (fun s => max (xP lam u - xP lam s) 0 * (lam s / (1 - s)) * Real.exp (-hP lam s))
      (fun s => lam s - (1 - u) * Real.exp (hP lam u) *
        (lam s / (1 - s) * Real.exp (-hP lam s))) (uIcc 0 u) := by
  intro s hs
  rw [uIcc_of_le hu0] at hs
  have hs1 : s < 1 := hs.2.trans_lt hu1
  have := xP_nonneg_le hm hv hs.1 hs.2 hu1.le
  simp only
  rw [max_eq_left (by linarith), xP_lt hu1, xP_lt hs1]
  have h1 : (1 - s) ≠ 0 := by linarith
  have h2 : Real.exp (hP lam s) * Real.exp (-hP lam s) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp
  linear_combination (lam s * (1 - s)) * h2

lemma fu_ii (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    IntervalIntegrable
      (fun s => max (xP lam u - xP lam s) 0 * (lam s / (1 - s)) * Real.exp (-hP lam s)) volume 0 u ∧
    IntervalIntegrable
      (fun s => max (xP lam u - xP lam s) 0 * (lam s / (1 - s)) * Real.exp (-hP lam s)) volume u 1 := by
  constructor
  · exact ((lam_ii hm hv hu0 hu1.le).sub ((w_ii hm hv hu0 hu1).const_mul _)).congr_uIoo
      fun s hs => (fu_left hm hv hu0 hu1 (uIoo_sub hs)).symm
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
      fun s hs => (fu_zero hm hv hu0 hu1 (uIoo_sub hs)).symm

lemma area_xP (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    areaP lam (xP lam u) = CP lam u - (1 - u) * (Real.exp (hP lam u) - 1) := by
  obtain ⟨h1, h2⟩ := fu_ii hm hv hu0 hu1
  unfold areaP
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr (fu_left hm hv hu0 hu1),
    intervalIntegral.integral_congr (fu_zero hm hv hu0 hu1), intervalIntegral.integral_zero,
    add_zero, intervalIntegral.integral_sub (lam_ii hm hv hu0 hu1.le)
      ((w_ii hm hv hu0 hu1).const_mul _),
    intervalIntegral.integral_const_mul, ftc hm hv hu0 hu1]
  unfold CP
  have : Real.exp (hP lam u) * Real.exp (-hP lam u) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1 - u) * this

lemma lin_eq (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    linArea lam u = CP lam u - (1 - u) * hP lam u := by
  have hz : EqOn (fun s => lam s * kappa u s) (fun _ => 0) (uIcc u 1) := by
    intro s hs
    rw [uIcc_of_le hu1.le] at hs
    simp [kappa, max_eq_right (by linarith [hs.1] : u - s ≤ 0)]
  have hl : EqOn (fun s => lam s * kappa u s) (fun s => lam s - (1 - u) * (lam s / (1 - s)))
      (uIcc 0 u) := by
    intro s hs
    rw [uIcc_of_le hu0] at hs
    have : (1 - s) ≠ 0 := by linarith [hs.2]
    simp only [kappa]
    rw [max_eq_left (by linarith [hs.2])]
    field_simp
    ring
  have i1 : IntervalIntegrable (fun s => lam s * kappa u s) volume 0 u :=
    ((lam_ii hm hv hu0 hu1.le).sub ((g_ii hm hv hu0 hu1).const_mul _)).congr_uIoo
      fun s hs => (hl (uIoo_sub hs)).symm
  have i2 : IntervalIntegrable (fun s => lam s * kappa u s) volume u 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun s hs => (hz (uIoo_sub hs)).symm
  unfold linArea
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, intervalIntegral.integral_congr hl,
    intervalIntegral.integral_congr hz, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_sub (lam_ii hm hv hu0 hu1.le) ((g_ii hm hv hu0 hu1).const_mul _),
    intervalIntegral.integral_const_mul]
  rfl

lemma area_lip (hm : Measurable lam) (hv : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1) {u x : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hx : xP lam u ≤ x) :
    areaP lam x ≤ areaP lam (xP lam u) + (x - xP lam u) := by
  obtain ⟨h1, h2⟩ := fu_ii hm hv hu0 hu1
  have hfu := h1.trans h2
  have hnn : 0 ≤ areaP lam (xP lam u) :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs =>
      mul_nonneg (mul_nonneg (le_max_right _ _) (g_nonneg hv hs)) (Real.exp_pos _).le
  by_cases hI : IntervalIntegrable
      (fun s => max (x - xP lam s) 0 * (lam s / (1 - s)) * Real.exp (-hP lam s)) volume 0 1
  · obtain ⟨hw, hw1⟩ := w_int hm hv
    have hmono := intervalIntegral.integral_mono_on zero_le_one (hI.sub hfu)
      (hw.const_mul (x - xP lam u)) fun s hs => by
        have hws := w_nonneg hv hs
        have hmax : max (x - xP lam s) 0 - max (xP lam u - xP lam s) 0 ≤ x - xP lam u :=
          by
            have := le_max_left (xP lam u - xP lam s) 0
            have := le_max_right (xP lam u - xP lam s) 0
            have : max (x - xP lam s) 0 ≤ max (xP lam u - xP lam s) 0 + (x - xP lam u) :=
              max_le (by linarith) (by linarith)
            linarith
        have := mul_le_mul_of_nonneg_right hmax hws
        linear_combination this
    rw [intervalIntegral.integral_sub hI hfu, intervalIntegral.integral_const_mul] at hmono
    have : (x - xP lam u) * (∫ s in (0 : ℝ)..1, lam s / (1 - s) * Real.exp (-hP lam s)) ≤
        x - xP lam u := mul_le_of_le_one_right (by linarith) hw1
    unfold areaP at hnn ⊢
    linarith
  · unfold areaP at hnn ⊢
    rw [intervalIntegral.integral_undef hI]
    linarith

lemma phi_strict : StrictMonoOn phi (Ico 0 1) := by
  have hne : ∀ x ∈ Ico (0 : ℝ) 1, (1 - x) ≠ 0 := fun x hx => by linarith [hx.2]
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
  · exact continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.sub continuousOn_id).log fun x hx => hne x hx))
  · intro x hx
    rw [interior_Ico] at hx
    have h1 : (1 - x) ≠ 0 := by linarith [hx.2]
    have hd : HasDerivAt phi (-Real.log (1 - x)) x := by
      have a := (hasDerivAt_id' x).const_sub 1
      have c : HasDerivAt (fun y => y + (1 - y) * Real.log (1 - y))
          (1 + (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)))) x :=
        (hasDerivAt_id' x).add (a.mul (a.log h1))
      have e : phi = fun y => y + (1 - y) * Real.log (1 - y) := rfl
      have e2 : (1 - x) * (-1 / (1 - x)) = -1 := by field_simp
      rw [e]; convert c using 1; rw [e2]; ring
    rw [hd.deriv]
    have : Real.log (1 - x) < 0 := Real.log_neg (by linarith [hx.2]) (by linarith [hx.1])
    linarith

lemma uA_lt {r : ℝ} : uA r < 1 := by unfold uA; linarith [Real.exp_pos (-r)]
lemma uA_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ uA r := by
  unfold uA; linarith [Real.exp_le_one_iff.2 (by linarith : -r ≤ 0)]

lemma phi_uA (r : ℝ) : phi (uA r) = tR r := by
  unfold phi uA tR
  rw [show 1 - (1 - Real.exp (-r)) = Real.exp (-r) by ring, Real.log_exp]
  ring

lemma qInv_tR {r : ℝ} (hr : 0 ≤ r) : qInv (tR r) = uA r := by
  unfold qInv
  refine IsLeast.csInf_eq ⟨⟨⟨uA_nonneg hr, uA_lt.le⟩, (phi_uA r).ge⟩, fun x hx => ?_⟩
  by_contra hlt
  push_neg at hlt
  have := phi_strict ⟨hx.1.1, hlt.trans uA_lt⟩ ⟨uA_nonneg hr, uA_lt⟩ hlt
  rw [phi_uA] at this
  linarith [hx.2]

lemma alloc_eq {r : ℝ} (hr : 0 ≤ r) : allocK K0 lam (tR r) = linArea lam (uA r) := by
  unfold allocK linArea
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ s : ℝ, s ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h1] with s hs hsI
  have : s < 1 := lt_of_le_of_ne (by rw [uIoc_of_le zero_le_one] at hsI; exact hsI.2) hs
  simp [K0, this, qInv_tR hr]

end OrderSelProphet.Kernel.L57

open OrderSelProphet.Kernel OrderSelProphet.Kernel.L57 in
theorem solution (lam : Profile) (r : ℝ) (hr : 0 ≤ r) :
    linArea lam.1 (uA r) - areaP lam.1 (xP lam.1 (uA r)) =
        Real.exp (-r) * (Real.exp (hExp lam.1 r) - 1 - hExp lam.1 r) ∧
      0 ≤ Real.exp (-r) * (Real.exp (hExp lam.1 r) - 1 - hExp lam.1 r) ∧
      1 - yK K0 lam.1 (tR r) ≤ (1 + hExp lam.1 r) * Real.exp (-r) := by
  obtain ⟨l, hm, hv⟩ := lam
  simp only
  have hu0 := uA_nonneg hr
  have hu1 : uA r < 1 := uA_lt
  have he : 1 - uA r = Real.exp (-r) := by unfold uA; ring
  have hh0 : 0 ≤ hExp l r := H_nonneg hm hv hu0 hu1
  have p1 : linArea l (uA r) - areaP l (xP l (uA r)) =
      Real.exp (-r) * (Real.exp (hExp l r) - 1 - hExp l r) := by
    rw [lin_eq hm hv hu0 hu1, area_xP hm hv hu0 hu1, ← he]
    unfold hExp; ring
  have p2 : 0 ≤ Real.exp (-r) * (Real.exp (hExp l r) - 1 - hExp l r) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (hExp l r)])
  refine ⟨p1, p2, ?_⟩
  set x := 1 - (1 + hExp l r) * Real.exp (-r) with hxdef
  have hxP : xP l (uA r) = 1 - Real.exp (-r) * Real.exp (hExp l r) := by
    rw [xP_lt hu1, he]; rfl
  have hgap : x - xP l (uA r) = Real.exp (-r) * (Real.exp (hExp l r) - 1 - hExp l r) := by
    rw [hxP, hxdef]; ring
  have hxge : xP l (uA r) ≤ x := by linarith
  have hx0 : 0 ≤ x := (xP_nonneg hm hv ⟨hu0, hu1.le⟩).trans hxge
  have hx1 : x ≤ 1 := by
    have : 0 ≤ (1 + hExp l r) * Real.exp (-r) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  have hA := area_lip hm hv hu0 hu1 hxge
  have hmem : x ∈ {y ∈ Icc (0 : ℝ) 1 | areaP l y ≤ allocK K0 l (tR r)} := by
    refine ⟨⟨hx0, hx1⟩, ?_⟩
    rw [alloc_eq hr]
    linarith
  have hle : x ≤ yK K0 l (tR r) := le_csSup ⟨1, fun y hy => hy.1.2⟩ hmem
  linarith
