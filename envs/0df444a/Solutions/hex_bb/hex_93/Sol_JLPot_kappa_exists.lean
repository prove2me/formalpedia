-- Prove2me | solution 1 for JLPot.kappa_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:41.939805+00:00
-- url     : https://prove2.me/submissions/3be850fe-29f0-4916-a4f2-49065e2b3cb9

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory Real Set Filter Topology

namespace KAAux

noncomputable def X (q : ℝ) : ℝ := 1 - q ^ 2 * exp (2 - 2 * q)
noncomputable def X' (q : ℝ) : ℝ := 2 * q * (q - 1) * exp (2 - 2 * q)

lemma hasDerivAt_X (q : ℝ) : HasDerivAt X (X' q) q := by
  have h1 : HasDerivAt (fun q : ℝ => 2 - 2 * q) (-2) q := by
    simpa using ((hasDerivAt_id q).const_mul 2).const_sub 2
  have h2 := ((hasDerivAt_pow 2 q).mul h1.exp).const_sub 1
  exact h2.congr_deriv (by rw [X']; norm_num; ring)

lemma continuous_X : Continuous X := by
  unfold X; fun_prop

lemma X_one : X 1 = 0 := by simp [X]

lemma strictMonoOn_X : StrictMonoOn X (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1) continuous_X.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' : (1:ℝ) < x := hx
  rw [(hasDerivAt_X x).deriv]
  unfold X'
  have : 0 < x - 1 := by linarith
  positivity

lemma X_lt_one (q : ℝ) (hq : 0 < q) : X q < 1 := by
  unfold X
  have : 0 < q ^ 2 * exp (2 - 2 * q) := by positivity
  linarith

lemma X_nonneg (q : ℝ) (hq : 1 ≤ q) : 0 ≤ X q := by
  rw [← X_one]; exact strictMonoOn_X.monotoneOn (mem_Ici.2 le_rfl) hq hq

lemma X_pos (q : ℝ) (hq : 1 < q) : 0 < X q := by
  rw [← X_one]; exact strictMonoOn_X (mem_Ici.2 le_rfl) (mem_Ici.2 hq.le) hq

lemma tendsto_aux : Tendsto (fun q : ℝ => q ^ 2 * exp (2 - 2 * q)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop (two_pos : (0:ℝ) < 2))).const_mul (exp 2 / 4)
  rw [mul_zero] at h
  refine h.congr (fun q => ?_)
  simp only [Function.comp_apply, id]
  rw [show (2:ℝ) - 2 * q = 2 + -(2 * q) by ring, Real.exp_add]
  ring

lemma exists_X_eq (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1) : ∃ q ∈ Ici (1:ℝ), X q = y := by
  have hev := (tendsto_aux.eventually (gt_mem_nhds (by linarith : (0:ℝ) < 1 - y))).and
    (eventually_ge_atTop (1:ℝ))
  obtain ⟨q0, hq0, hq01⟩ := hev.exists
  have hy : y ∈ Icc (X 1) (X q0) := by
    rw [X_one]; refine ⟨h0, ?_⟩; unfold X; linarith
  obtain ⟨q, hq, hXq⟩ := intermediate_value_Icc hq01 continuous_X.continuousOn hy
  exact ⟨q, hq.1, hXq⟩

noncomputable def Q (y : ℝ) : ℝ := Function.invFunOn X (Ici 1) y

lemma Q_spec (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1) : 1 ≤ Q y ∧ X (Q y) = y := by
  have hex := exists_X_eq y h0 h1
  have hmem : y ∈ X '' Ici 1 := by obtain ⟨q, hq, h⟩ := hex; exact ⟨q, hq, h⟩
  exact ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩

lemma Q_X (q : ℝ) (hq : 1 ≤ q) : Q (X q) = q := by
  have h := Q_spec (X q) (X_nonneg q hq) (X_lt_one q (by linarith))
  exact strictMonoOn_X.injOn h.1 hq h.2

lemma Q_zero : Q 0 = 1 := by
  have := Q_X 1 le_rfl; rwa [X_one] at this

lemma Q_strictMonoOn : StrictMonoOn Q (Ico 0 1) := by
  intro a ha b hb hab
  have hA := Q_spec a ha.1 ha.2
  have hB := Q_spec b hb.1 hb.2
  by_contra hc
  push Not at hc
  have := strictMonoOn_X.monotoneOn hB.1 hA.1 hc
  rw [hA.2, hB.2] at this
  linarith

lemma Q_gt_one (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : 1 < Q y := by
  have h := Q_spec y h0.le h1
  rcases h.1.lt_or_eq with h' | h'
  · exact h'
  · have := h.2; rw [← h', X_one] at this; linarith

lemma Ioi_sub_image : Ioi (1:ℝ) ⊆ Q '' Ioo 0 1 := by
  intro q hq
  exact ⟨X q, ⟨X_pos q hq, X_lt_one q (by linarith [mem_Ioi.1 hq])⟩, Q_X q (le_of_lt hq)⟩

lemma Q_continuousAt (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : ContinuousAt Q y := by
  apply (Q_strictMonoOn.mono Ioo_subset_Ico_self).continuousAt_of_image_mem_nhds
    (Ioo_mem_nhds h0 h1)
  exact mem_of_superset (Ioi_mem_nhds (Q_gt_one y h0 h1)) Ioi_sub_image

lemma Q_continuousWithinAt_zero : ContinuousWithinAt Q (Ici 0) 0 := by
  apply Q_strictMonoOn.continuousWithinAt_right_of_surjOn (Ico_mem_nhdsGE (by norm_num))
  rw [Q_zero]
  intro q hq
  obtain ⟨y, hy, h⟩ := Ioi_sub_image hq
  exact ⟨y, Ioo_subset_Ico_self hy, h⟩

/-! ### The reparametrized calibration `Kt` -/

noncomputable def K (q : ℝ) : ℝ := exp (2 - 2 * q) * (q - 1) ^ 2
noncomputable def Kt (q : ℝ) : ℝ := if q ≤ 2 then K q else exp (-2)
noncomputable def D (q : ℝ) : ℝ := 2 * (q - 1) * max 0 (2 - q) * exp (2 - 2 * q)

lemma hasDerivAt_K (q : ℝ) : HasDerivAt K (2 * (q - 1) * (2 - q) * exp (2 - 2 * q)) q := by
  have h1 : HasDerivAt (fun q : ℝ => 2 - 2 * q) (-2) q := by
    simpa using ((hasDerivAt_id q).const_mul 2).const_sub 2
  have h2 := h1.exp.mul ((hasDerivAt_id q).sub_const 1 |>.pow 2)
  exact h2.congr_deriv (by norm_num; ring)

lemma K_two : K 2 = exp (-2) := by
  simp only [K]; norm_num

lemma hasDerivAt_Kt (q : ℝ) : HasDerivAt Kt (D q) q := by
  rcases lt_trichotomy q 2 with h | h | h
  · have hD : D q = 2 * (q - 1) * (2 - q) * exp (2 - 2 * q) := by
      simp only [D]; rw [max_eq_right (by linarith)]
    rw [hD]
    apply (hasDerivAt_K q).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    simp only [Kt, if_pos (le_of_lt (mem_Iio.1 hy))]
  · subst h
    have hD : D 2 = 0 := by simp [D]
    rw [hD]
    have hl : HasDerivWithinAt Kt 0 (Iic 2) 2 := by
      have := (hasDerivAt_K 2).hasDerivWithinAt (s := Iic 2)
      norm_num at this
      exact this.congr (fun y hy => by simp only [Kt, if_pos (mem_Iic.1 hy)])
        (by simp only [Kt, if_pos le_rfl])
    have hr : HasDerivWithinAt Kt 0 (Ici 2) 2 := by
      have := (hasDerivAt_const (2:ℝ) (exp (-2))).hasDerivWithinAt (s := Ici 2)
      refine this.congr (fun y hy => ?_) ?_
      · simp only [Kt]
        split_ifs with h'
        · have : y = 2 := le_antisymm h' (mem_Ici.1 hy)
          subst this; exact K_two
        · rfl
      · simp only [Kt, if_pos le_rfl]; exact K_two
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hD : D q = 0 := by simp only [D]; rw [max_eq_left (by linarith)]; ring
    rw [hD]
    apply (hasDerivAt_const q (exp (-2))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp only [Kt, if_neg (not_le.2 (mem_Ioi.1 hy))]

lemma continuous_Kt : Continuous Kt :=
  continuous_iff_continuousAt.2 fun q => (hasDerivAt_Kt q).continuousAt

lemma D_nonneg (q : ℝ) (hq : 1 ≤ q) : 0 ≤ D q := by
  unfold D
  have : 0 ≤ q - 1 := by linarith
  have : 0 ≤ max 0 (2 - q) := le_max_left _ _
  positivity

lemma monotoneOn_Kt : MonotoneOn Kt (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_Kt.continuousOn
  · exact fun q _ => (hasDerivAt_Kt q).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [interior_Ici] at hq
    rw [(hasDerivAt_Kt q).deriv]
    exact D_nonneg q (le_of_lt hq)

lemma Kt_one : Kt 1 = 0 := by simp [Kt, K]

lemma Kt_ge_two (q : ℝ) (hq : 2 ≤ q) : Kt q = exp (-2) := by
  simp only [Kt]
  split_ifs with h
  · have : q = 2 := le_antisymm h hq
    subst this; exact K_two
  · rfl

lemma Kt_bounds (q : ℝ) (hq : 1 ≤ q) : 0 ≤ Kt q ∧ Kt q ≤ exp (-2) := by
  constructor
  · rw [← Kt_one]; exact monotoneOn_Kt (mem_Ici.2 le_rfl) hq hq
  · rcases le_total q 2 with h | h
    · rw [← Kt_ge_two 2 le_rfl]; exact monotoneOn_Kt hq (mem_Ici.2 (by norm_num)) h
    · rw [Kt_ge_two q h]

/-! ### The calibration function `kap` -/

noncomputable def kap (x : ℝ) : ℝ := if x ≤ 0 then 0 else if x < 1 then Kt (Q x) else exp (-2)
noncomputable def kap' (x : ℝ) : ℝ := if x < 1 then max 0 (2 - Q x) / Q x else 0

noncomputable def xs : ℝ := X 2

lemma xs_pos : 0 < xs := X_pos 2 (by norm_num)
lemma xs_lt_one : xs < 1 := X_lt_one 2 (by norm_num)

lemma kap_eq (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : kap x = Kt (Q x) := by
  rcases h0.lt_or_eq with h | h
  · simp only [kap, if_neg (not_le.2 h), if_pos h1]
  · subst h; simp only [kap, le_refl, if_true, Q_zero, Kt_one]

lemma Q_ge_two (x : ℝ) (hx : xs ≤ x) (h1 : x < 1) : 2 ≤ Q x := by
  have := Q_strictMonoOn.monotoneOn ⟨xs_pos.le, xs_lt_one⟩ ⟨xs_pos.le.trans hx, h1⟩ hx
  rwa [xs, Q_X 2 (by norm_num)] at this

lemma Q_gt_two (x : ℝ) (hx : xs < x) (h1 : x < 1) : 2 < Q x := by
  have := Q_strictMonoOn ⟨xs_pos.le, xs_lt_one⟩ ⟨xs_pos.le.trans hx.le, h1⟩ hx
  rwa [xs, Q_X 2 (by norm_num)] at this

lemma kap_const (x : ℝ) (hx : xs ≤ x) : kap x = exp (-2) := by
  rcases lt_or_ge x 1 with h1 | h1
  · rw [kap_eq x (xs_pos.le.trans hx) h1, Kt_ge_two _ (Q_ge_two x hx h1)]
  · simp only [kap, if_neg (not_le.2 (lt_of_lt_of_le one_pos h1)), if_neg (not_lt.2 h1)]

lemma kap'_zero_of (x : ℝ) (hx : xs < x) : kap' x = 0 := by
  simp only [kap']
  split_ifs with h1
  · rw [max_eq_left (by linarith [Q_gt_two x hx h1])]; simp
  · rfl

lemma kap_bounds (x : ℝ) : 0 ≤ kap x ∧ kap x ≤ exp (-2) := by
  simp only [kap]
  split_ifs with h0 h1
  · exact ⟨le_rfl, (exp_pos _).le⟩
  · exact Kt_bounds _ (Q_spec x (le_of_lt (not_le.1 h0)) h1).1
  · exact ⟨(exp_pos _).le, le_rfl⟩

lemma kap_deriv_mid (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt kap (kap' x) x := by
  have hq := Q_gt_one x h0 h1
  have hQ : HasDerivAt Q (X' (Q x))⁻¹ x := by
    apply HasDerivAt.of_local_left_inverse (Q_continuousAt x h0 h1) (hasDerivAt_X (Q x))
    · unfold X'
      have : 0 < Q x - 1 := by linarith
      positivity
    · filter_upwards [Ioo_mem_nhds h0 h1] with y hy
      exact (Q_spec y hy.1.le hy.2).2
  have hc := (hasDerivAt_Kt (Q x)).comp x hQ
  have heq : D (Q x) * (X' (Q x))⁻¹ = kap' x := by
    simp only [kap', if_pos h1, D, X']
    have : 0 < Q x - 1 := by linarith
    have : 0 < exp (2 - 2 * Q x) := exp_pos _
    field_simp
  rw [← heq]
  apply hc.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  simp only [Function.comp_apply]
  exact kap_eq y hy.1.le hy.2

lemma kap_deriv (x : ℝ) (h0 : 0 < x) : HasDerivAt kap (kap' x) x := by
  rcases lt_or_ge x 1 with h1 | h1
  · exact kap_deriv_mid x h0 h1
  · have hx : xs < x := lt_of_lt_of_le xs_lt_one h1
    rw [kap'_zero_of x hx]
    apply (hasDerivAt_const x (exp (-2))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact kap_const y (le_of_lt hy)

lemma kap_continuous : Continuous kap := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with h | h | h
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [Iio_mem_nhds h] with y hy
    simp only [kap, if_pos (le_of_lt (mem_Iio.1 hy))]
  · subst h
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · apply (continuousWithinAt_const (b := (0:ℝ))).congr
      · intro y hy; simp only [kap, if_pos (mem_Iic.1 hy)]
      · simp [kap]
    · have hc : ContinuousWithinAt (Kt ∘ Q) (Ici 0) 0 :=
        continuous_Kt.continuousAt.comp_continuousWithinAt Q_continuousWithinAt_zero
      apply hc.congr_of_eventuallyEq
      · filter_upwards [Ico_mem_nhdsGE (by norm_num : (0:ℝ) < 1)] with y hy
        exact kap_eq y hy.1 hy.2
      · exact kap_eq 0 le_rfl one_pos
  · exact (kap_deriv x h).continuousAt

lemma kap_monotone : Monotone kap := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · rw [show kap x = 0 by simp [kap, hx]]; exact (kap_bounds y).1
  push Not at hx
  rcases lt_or_ge y 1 with hy | hy
  · rw [kap_eq x hx.le (lt_of_le_of_lt hxy hy), kap_eq y (hx.le.trans hxy) hy]
    have hQ := Q_strictMonoOn.monotoneOn ⟨hx.le, lt_of_le_of_lt hxy hy⟩
      ⟨hx.le.trans hxy, hy⟩ hxy
    exact monotoneOn_Kt (Q_spec x hx.le (lt_of_le_of_lt hxy hy)).1
      (Q_spec y (hx.le.trans hxy) hy).1 hQ
  · rw [kap_const y (xs_lt_one.le.trans hy)]; exact (kap_bounds x).2

/-- Key exponential inequality: `2 - q ≤ q * exp (2 - 2q)` for `1 ≤ q ≤ 2`. -/
lemma key_exp (q : ℝ) (h1 : 1 ≤ q) (h2 : q ≤ 2) : 2 - q ≤ q * exp (2 - 2 * q) := by
  rcases h2.lt_or_eq with h2 | h2
  · set t := q - 1 with ht
    have t0 : 0 ≤ t := by linarith
    have t1 : t < 1 := by linarith
    have habs : |t| < 1 := by rw [abs_of_nonneg t0]; exact t1
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
    have hle := le_hasSum hs 0 (fun j _ => by positivity)
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at hle
    have hpos1 : 0 < 1 + t := by linarith
    have hpos2 : 0 < 1 - t := by linarith
    have hexp : exp (2 * t) ≤ (1 + t) / (1 - t) := by
      rw [← Real.exp_log (div_pos hpos1 hpos2), Real.log_div hpos1.ne' hpos2.ne']
      exact Real.exp_le_exp.2 hle
    rw [le_div_iff₀ hpos2] at hexp
    have he : exp (2 - 2 * q) * exp (2 * t) = 1 := by
      rw [← Real.exp_add, ht]; ring_nf; simp
    have hE : 0 < exp (2 - 2 * q) := exp_pos _
    have hm := mul_le_mul_of_nonneg_left hexp hE.le
    have h' : exp (2 - 2 * q) * (exp (2 * t) * (1 - t)) = 1 - t := by
      rw [← mul_assoc, he, one_mul]
    rw [h'] at hm
    have h'' : exp (2 - 2 * q) * (1 + t) = q * exp (2 - 2 * q) := by rw [ht]; ring
    rw [h''] at hm
    have : 2 - q = 1 - t := by rw [ht]; ring
    linarith
  · subst h2; norm_num; positivity

lemma kap_x_deriv_le (x : ℝ) (h0 : 0 < x) : kap' x * x ≤ kap x := by
  rcases le_or_gt x xs with hx | hx
  · have h1 : x < 1 := lt_of_le_of_lt hx xs_lt_one
    have hq := Q_spec x h0.le h1
    have hq2 : Q x ≤ 2 := by
      by_contra hc; push Not at hc
      have := strictMonoOn_X (mem_Ici.2 (by norm_num : (1:ℝ) ≤ 2)) (mem_Ici.2 hq.1) hc
      rw [hq.2] at this; exact absurd hx (not_le.2 this)
    set q := Q x with hqdef
    have hkx : kap x = exp (2 - 2 * q) * (q - 1) ^ 2 := by
      rw [kap_eq x h0.le h1, Kt, if_pos hq2, K]
    have hk' : kap' x = (2 - q) / q := by
      simp only [kap', if_pos h1]; rw [max_eq_right (by linarith)]
    have hxq : x = 1 - q ^ 2 * exp (2 - 2 * q) := by rw [← hq.2]; rfl
    rw [hkx, hk', hxq]
    have hqpos : 0 < q := by linarith [hq.1]
    have key := key_exp q hq.1 hq2
    rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
    nlinarith [exp_pos (2 - 2 * q)]
  · rw [kap'_zero_of x hx, zero_mul]; exact (kap_bounds x).1

lemma kap_div_antitone : AntitoneOn (fun x => kap x / x) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => kap x / x)
      ((kap' x * x - kap x * 1) / x ^ 2) x := fun x hx =>
    (kap_deriv x hx).div (hasDerivAt_id x) (ne_of_gt hx)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hd x hx).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have := kap_x_deriv_le x hx
    linarith

lemma kap'_continuousOn : ContinuousOn kap' (Icc 0 1) := by
  intro x hx
  rcases hx.2.lt_or_eq with h1 | h1
  · have hQ : ContinuousWithinAt Q (Icc 0 1) x := by
      rcases hx.1.lt_or_eq with h0 | h0
      · exact (Q_continuousAt x h0 h1).continuousWithinAt
      · subst h0; exact Q_continuousWithinAt_zero.mono Icc_subset_Ici_self
    have hQne : Q x ≠ 0 := by linarith [(Q_spec x hx.1 h1).1]
    have hg : ContinuousWithinAt (fun y => max 0 (2 - Q y) / Q y) (Icc 0 1) x :=
      (continuousWithinAt_const.max (continuousWithinAt_const.sub hQ)).div hQ hQne
    apply hg.congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with y hy
      simp only [kap', if_pos (mem_Iio.1 hy)]
    · simp only [kap', if_pos h1]
  · subst h1
    apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds xs_lt_one)] with y hy
      exact kap'_zero_of y hy
    · simp [kap']

lemma kap'_bounds (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ kap' x ∧ kap' x ≤ 1 := by
  simp only [kap']
  split_ifs with h1
  · have hq := (Q_spec x hx.1 h1).1
    have hqpos : 0 < Q x := by linarith
    refine ⟨div_nonneg (le_max_left _ _) hqpos.le, ?_⟩
    rw [div_le_one hqpos]
    exact max_le hqpos.le (by linarith)
  · exact ⟨le_rfl, zero_le_one⟩

lemma kap_K2 (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    1 ≤ kap' x + 2 * Real.sqrt (kap x / (1 - x)) := by
  have hq := Q_spec x hx.1 hx.2
  set q := Q x with hqdef
  have hqpos : 0 < q := by linarith [hq.1]
  have h1x : 1 - x = q ^ 2 * exp (2 - 2 * q) := by
    rw [← hq.2]; simp only [X]; ring
  have hE : 0 < exp (2 - 2 * q) := exp_pos _
  rw [kap_eq x hx.1 hx.2, h1x]
  simp only [kap', if_pos hx.2]
  rw [← hqdef]
  rcases le_or_gt q 2 with hq2 | hq2
  · rw [max_eq_right (by linarith), Kt, if_pos hq2, K]
    have : exp (2 - 2 * q) * (q - 1) ^ 2 / (q ^ 2 * exp (2 - 2 * q)) = ((q - 1) / q) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_sq (div_nonneg (by linarith [hq.1]) hqpos.le)]
    have h3 : (2 - q) / q + 2 * ((q - 1) / q) = 1 := by field_simp; ring
    rw [h3]
  · rw [max_eq_left (by linarith), zero_div, zero_add, Kt_ge_two q hq2.le]
    have hge : (1:ℝ) / 4 ≤ exp (-2) / (q ^ 2 * exp (2 - 2 * q)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := Real.add_one_le_exp (q - 2)
      have h2 : exp (-2) / exp (2 - 2 * q) = exp (q - 2) ^ 2 := by
        rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h3 : exp (-2) = exp (q - 2) ^ 2 * exp (2 - 2 * q) := by
        rw [← h2]; field_simp
      rw [h3]
      have : q / 2 ≤ exp (q - 2) := by linarith
      have hq0 : 0 ≤ q / 2 := by linarith
      have : (q / 2) ^ 2 ≤ exp (q - 2) ^ 2 := pow_le_pow_left₀ hq0 this 2
      nlinarith
    have : (1:ℝ) / 2 ≤ Real.sqrt (exp (-2) / (q ^ 2 * exp (2 - 2 * q))) := by
      rw [show (1:ℝ) / 2 = Real.sqrt (1 / 4) by
        rw [show (1:ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hge
    linarith

end KAAux

open KAAux in
theorem solution : ∃ κ κ' : ℝ → ℝ, Monotone κ ∧ Continuous κ ∧ κ 0 = 0 ∧
    (∀ x, 0 ≤ κ x ∧ κ x ≤ Real.exp (-2)) ∧ (∀ x, 1 ≤ x → κ x = Real.exp (-2)) ∧
    (∀ x y, 0 < x → x ≤ y → κ y / y ≤ κ x / x) ∧
    (∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt κ (κ' x) x) ∧ ContinuousOn κ' (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ κ' x ∧ κ' x ≤ 1) ∧
    (∀ x ∈ Set.Ico (0:ℝ) 1, 1 ≤ κ' x + 2 * Real.sqrt (κ x / (1 - x))) := by
  refine ⟨kap, kap', kap_monotone, kap_continuous, by simp [kap], kap_bounds,
    fun x hx => kap_const x (xs_lt_one.le.trans hx), ?_, fun x hx => kap_deriv x hx.1,
    kap'_continuousOn, kap'_bounds, kap_K2⟩
  intro x y hx hxy
  exact kap_div_antitone (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy
