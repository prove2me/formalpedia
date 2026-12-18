-- Prove2me | solution 1 for OLOBidRobust.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:25:08.956092+00:00
-- url     : https://prove2.me/submissions/e26bf2d3-4d7a-4e4b-9d36-e8139ec269ad

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_9e.hex_b6.Def_OLOBidRobust_Example

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma exDensity_nonneg (x : ℝ) : 0 ≤ exDensity x := by
  unfold exDensity; split_ifs <;> positivity

lemma exDensity_le (x : ℝ) : exDensity x ≤ 8 := by
  unfold exDensity
  split_ifs with h1 h2 h3
  · norm_num
  · push Not at h1
    have hx : (1 : ℝ) / 64 < x ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  · norm_num
  · norm_num

lemma measurable_exDensity : Measurable exDensity := by
  unfold exDensity
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iio (by fun_prop) ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma exDensity_zero_of_le {x : ℝ} (hx : x ≤ 1 / 8) : exDensity x = 0 := by
  unfold exDensity; rw [if_pos hx]

lemma exDensity_zero_of_gt {x : ℝ} (hx : 1 < x) : exDensity x = 0 := by
  unfold exDensity
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]

lemma exDensity_mid {x : ℝ} (h1 : 1 / 8 < x) (h2 : x < 3 / 4) : exDensity x = 1 / (8 * x ^ 2) := by
  unfold exDensity; rw [if_neg (by linarith), if_pos h2]

lemma exDensity_top {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 1) : exDensity x = 2 / 3 := by
  unfold exDensity; rw [if_neg (by linarith), if_neg (by linarith), if_pos h2]

lemma integrable_exDensity : Integrable exDensity volume := by
  refine Integrable.mono' (g := (Icc (0 : ℝ) 1).indicator (fun _ => (8 : ℝ))) ?_
    measurable_exDensity.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
  · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  · rw [Real.norm_eq_abs, abs_of_nonneg (exDensity_nonneg x)]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; exact exDensity_le x
    · rw [Set.indicator_of_notMem hx]
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · exact (exDensity_zero_of_le (by linarith)).le
      · exact (exDensity_zero_of_gt hx).le

/-- Integrals against `exMu` are integrals against the density. -/
lemma integral_exMu (g : ℝ → ℝ) : ∫ x, g x ∂exMu = ∫ x, exDensity x * g x := by
  unfold exMu
  rw [integral_withDensity_eq_integral_toReal_smul measurable_exDensity.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (exDensity_nonneg x)]

lemma exMu_apply (S : Set ℝ) (hS : MeasurableSet S) :
    exMu S = ENNReal.ofReal (∫ x in S, exDensity x) := by
  unfold exMu
  rw [withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal integrable_exDensity.integrableOn
    (Filter.Eventually.of_forall exDensity_nonneg)]

lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- `∫_a^b (x − c)/(8x²) dx`. -/
lemma integral_rat {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (x - c) / (8 * x ^ 2) =
      (Real.log b - Real.log a) / 8 + c / (8 * b) - c / (8 * a) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.log x / 8 + c / 8 * x⁻¹)]
  · have hb : 0 < b := lt_of_lt_of_le ha hab
    field_simp
    ring
  · intro x hx
    have hx0 := hpos x hx
    have := ((Real.hasDerivAt_log hx0.ne').div_const 8).add ((hasDerivAt_inv hx0.ne').const_mul (c / 8))
    refine this.congr_deriv ?_
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)
    have := hpos x hx; positivity

/-- `∫_a^b 1/(8x²) dx`. -/
lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, 1 / (8 * x ^ 2) = 1 / (8 * a) - 1 / (8 * b) := by
  have hpos : ∀ x ∈ uIcc a b, 0 < x := fun x hx => by
    rw [uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(1 / 8) * x⁻¹)]
  · have hb : 0 < b := lt_of_lt_of_le ha hab
    field_simp
    ring
  · intro x hx
    have hx0 := hpos x hx
    have := (hasDerivAt_inv hx0.ne').const_mul (-(1 / 8 : ℝ))
    refine this.congr_deriv ?_
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => ?_)
    have := hpos x hx; positivity

lemma intervalIntegral_exDensity_mid {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4)
    (h : ℝ → ℝ) :
    ∫ x in a..b, exDensity x * h x = ∫ x in a..b, h x / (8 * x ^ 2) :=
  intervalIntegral_congr_Ioo hab (fun x hx => by
    rw [exDensity_mid (by linarith [hx.1]) (by linarith [hx.2])]; ring)

lemma intervalIntegral_exDensity_top {a b : ℝ} (ha : 3 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ℝ → ℝ) :
    ∫ x in a..b, exDensity x * h x = ∫ x in a..b, 2 / 3 * h x :=
  intervalIntegral_congr_Ioo hab (fun x hx => by
    rw [exDensity_top (by linarith [hx.1]) (by linarith [hx.2])])

lemma setIntegral_Ioc_exMu {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Ioc a b, g x ∂exMu = ∫ x in a..b, exDensity x * g x := by
  rw [← integral_indicator measurableSet_Ioc, integral_exMu, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  congr 1; ext x
  by_cases hx : x ∈ Ioc a b <;> simp [Set.indicator, hx]

/-- The mass of `(a, b]` for `1/8 ≤ a ≤ b ≤ 3/4`. -/
lemma intervalIntegral_dens_mid {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    ∫ x in a..b, exDensity x = 1 / (8 * a) - 1 / (8 * b) := by
  have := intervalIntegral_exDensity_mid ha hab hb (fun _ => 1)
  simp only [mul_one] at this
  rw [this, integral_inv_sq (by linarith) hab]

lemma intervalIntegral_dens_top {a b : ℝ} (ha : 3 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in a..b, exDensity x = 2 / 3 * (b - a) := by
  have := intervalIntegral_exDensity_top ha hab hb (fun _ => 1)
  simp only [mul_one] at this
  rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma intervalIntegral_dens_low {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1 / 8) :
    ∫ x in a..b, exDensity x = 0 := by
  rw [intervalIntegral_congr_Ioo hab (g := fun _ => 0) (fun x hx => exDensity_zero_of_le
    (by linarith [hx.2]))]
  simp

lemma exMu_Ioc {a b : ℝ} (hab : a ≤ b) :
    exMu (Ioc a b) = ENNReal.ofReal (∫ x in a..b, exDensity x) := by
  rw [exMu_apply _ measurableSet_Ioc, intervalIntegral.integral_of_le hab]

lemma exMu_Iic_eighth : exMu (Iic (1 / 8)) = 0 := by
  rw [exMu_apply _ measurableSet_Iic, setIntegral_eq_zero_of_forall_eq_zero (t := Iic (1 / 8))
    (fun x (hx : x ∈ Iic (1 / 8)) => exDensity_zero_of_le hx)]
  simp

lemma exMu_Ioi_one : exMu (Ioi 1) = 0 := by
  rw [exMu_apply _ measurableSet_Ioi, setIntegral_eq_zero_of_forall_eq_zero (t := Ioi 1)
    (fun x (hx : x ∈ Ioi 1) => exDensity_zero_of_gt hx)]
  simp

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma genInv_mem (F : ℝ → ℝ) (y : ℝ) : genInv F y ∈ Icc (0 : ℝ) 1 := by
  unfold genInv
  by_cases h : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ y ≤ F v}.Nonempty
  · obtain ⟨w, hw⟩ := h
    constructor
    · exact le_csInf ⟨w, hw⟩ (fun v hv => hv.1.1)
    · exact (csInf_le ⟨0, fun v hv => hv.1.1⟩ hw).trans hw.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
    exact ⟨le_rfl, zero_le_one⟩

lemma myer_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    BddAbove ((fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have h1 := cdf_nonneg μ r
  have h2 := cdf_le_one μ r
  nlinarith [hr.1, hr.2]

lemma myer_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 ≤ Myer (cdf μ) := by
  unfold Myer
  have : (0 : ℝ) * (1 - cdf μ 0) ∈ (fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have := le_csSup (myer_bdd μ) this
  simpa using this

/-- `y · F⁻(1 − y) ≤ Myer(F)` for `y ∈ [0, 1]`. -/
lemma mul_genInv_le_myer (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ)
    (hy0 : 0 ≤ y) :
    y * genInv (cdf μ) (1 - y) ≤ Myer (cdf μ) := by
  set r := genInv (cdf μ) (1 - y) with hr
  have hrmem := genInv_mem (cdf μ) (1 - y)
  rcases eq_or_lt_of_le hy0 with hy | hy
  · rw [← hy, zero_mul]; exact myer_nonneg μ
  rcases eq_or_lt_of_le hrmem.1 with hr0 | hr0
  · have : r = 0 := hr0.symm
    rw [this, mul_zero]; exact myer_nonneg μ
  refine le_of_forall_lt_imp_le_of_dense (fun c hc => ?_)
  -- pick r' = max (c / y) 0 < r
  set r' := max (c / y) 0 with hr'
  have hcy : c / y < r := by rw [div_lt_iff₀ hy]; linarith
  have hr'r : r' < r := max_lt hcy hr0
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hr'1 : r' ≤ 1 := hr'r.le.trans hrmem.2
  -- F r' < 1 - y
  have hF : cdf μ r' < 1 - y := by
    by_contra hcon
    push Not at hcon
    have : r ≤ r' := csInf_le ⟨0, fun v hv => hv.1.1⟩ ⟨⟨hr'0, hr'1⟩, hcon⟩
    linarith
  have hmem : r' * (1 - cdf μ r') ∈ (fun r => r * (1 - cdf μ r)) '' Icc (0 : ℝ) 1 :=
    ⟨r', ⟨hr'0, hr'1⟩, rfl⟩
  have h1 := le_csSup (myer_bdd μ) hmem
  have h2 : c ≤ r' * y := by
    have : c / y ≤ r' := le_max_left _ _
    rwa [div_le_iff₀ hy] at this
  have h3 : r' * y ≤ r' * (1 - cdf μ r') := mul_le_mul_of_nonneg_left (by linarith) hr'0
  unfold Myer
  linarith

lemma bid_le_iff {ε : ℝ} (hε : 0 < ε) {K : ℕ} (i j : Fin (K + 1)) :
    bid ε i ≤ bid ε j ↔ i ≤ j := by
  unfold bid
  rw [mul_le_mul_iff_left₀ hε, Nat.cast_le]
  exact Iff.rfl

/-- The pointwise Abel identity `1(i ≤ n) b_n = b_i 1(i ≤ n) + ε ∑_{k ≥ i} 1(k + 1 ≤ n)`. -/
lemma rev_pointwise {ε : ℝ} (hε : 0 < ε) {K : ℕ} (i n : Fin (K + 1)) :
    (if bid ε i ≤ bid ε n then bid ε n else 0) =
      bid ε i * (if i ≤ n then 1 else 0) +
        ε * ∑ k : Fin K, (if i.val ≤ k.val then (if k.val + 1 ≤ n.val then (1 : ℝ) else 0) else 0) := by
  simp only [bid_le_iff hε]
  have hcount : ∑ k : Fin K, (if i.val ≤ k.val then (if k.val + 1 ≤ n.val then (1 : ℝ) else 0) else 0)
      = ((Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : i.val ≤ k.val <;> by_cases h2 : k.val + 1 ≤ n.val <;> simp [h1, h2]
  rw [hcount]
  have hcard : (Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).card =
      n.val - i.val := by
    have : (Finset.univ.filter (fun k : Fin K => i.val ≤ k.val ∧ k.val + 1 ≤ n.val)).map
        Fin.valEmbedding = Finset.Ico i.val n.val := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_Ico]
      constructor
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
      · intro h; exact ⟨⟨m, by omega⟩, ⟨h.1, by simp; omega⟩, rfl⟩
    rw [← Finset.card_map, this, Nat.card_Ico]
  rw [hcard]
  unfold bid
  by_cases h : i ≤ n
  · have h' : i.val ≤ n.val := h
    rw [if_pos h, if_pos h, Nat.cast_sub h']
    ring
  · have h' : n.val < i.val := by
      rw [Fin.le_iff_val_le_val] at h; omega
    rw [if_neg h, if_neg h, Nat.sub_eq_zero_of_le h'.le]
    simp

lemma ite_one_eq_indicator (P : ℝ → Prop) [DecidablePred P] :
    (fun v => if P v then (1 : ℝ) else 0) = {v | P v}.indicator 1 := by
  ext v; simp [Set.indicator]

lemma integral_ite_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {v | P v}) :
    ∫ v, (if P v then (1 : ℝ) else 0) ∂μ = (μ {v | P v}).toReal := by
  rw [ite_one_eq_indicator, integral_indicator_one hP, measureReal_def]

lemma integrable_ite_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {v | P v}) :
    Integrable (fun v => if P v then (1 : ℝ) else 0) μ := by
  rw [ite_one_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator hP

/-- Revenue of a measurable strategy against `h = b_i`, in quantile form. -/
lemma revSb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i = bid ε i * (μ {v | i ≤ s v}).toReal +
      ε * ∑ k : Fin K, (if i.val ≤ k.val then pS μ s k else 0) := by
  unfold RevSb
  simp_rw [rev_pointwise hε i]
  have hmS : ∀ (P : Fin (K + 1) → Prop), MeasurableSet {v | P (s v)} := fun P =>
    hs (MeasurableSet.of_discrete (s := {n | P n}))
  have hint1 : Integrable (fun v => bid ε i * (if i ≤ s v then (1 : ℝ) else 0)) μ :=
    (integrable_ite_one μ (fun v => i ≤ s v) (hmS (fun n => i ≤ n))).const_mul _
  have hintk : ∀ k : Fin K, Integrable (fun v =>
      (if i.val ≤ k.val then (if k.val + 1 ≤ (s v).val then (1 : ℝ) else 0) else 0)) μ := by
    intro k
    by_cases h1 : i.val ≤ k.val
    · simp only [h1, if_true]
      exact integrable_ite_one μ (fun v => k.val + 1 ≤ (s v).val) (hmS (fun n => k.val + 1 ≤ n.val))
    · simp only [h1, if_false]; exact integrable_const _
  rw [integral_add hint1 ((integrable_finset_sum _ (fun k _ => hintk k)).const_mul ε),
    integral_const_mul, integral_const_mul, integral_finset_sum _ (fun k _ => hintk k)]
  congr 1
  · congr 1
    exact integral_ite_one μ (fun v => i ≤ s v) (hmS (fun n => i ≤ n))
  · congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h1 : i.val ≤ k.val
    · simp only [if_pos h1]
      exact integral_ite_one μ (fun v => k.val + 1 ≤ (s v).val) (hmS (fun n => k.val + 1 ≤ n.val))
    · simp [h1]

lemma pS_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K) (k : Fin K) :
    pS μ s k ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    unfold pS
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)⟩

/-- One round of Theorem 2: `Rev(s, b_i) ≤ Myer(F) + ⟨∇u(p | F, b_i), 0 − p⟩`. -/
lemma round_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i ≤ Myer (cdf μ) +
      ∑ k, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) := by
  rw [revSb_eq μ hε s hs i]
  by_cases hi : i.val = 0
  · have hb : bid ε i = 0 := by simp [bid, hi]
    rw [hb, zero_mul, zero_add]
    have hg : ∀ k : Fin K, gradP (cdf μ) ε (pS μ s) i k = -ε := by
      intro k; unfold gradP; rw [if_neg (by omega), if_neg (by omega)]
    simp_rw [hg, hi, zero_le, if_true]
    have := myer_nonneg μ
    rw [Finset.mul_sum]
    have : ∑ k : Fin K, -ε * (0 - pS μ s k) = ∑ k : Fin K, ε * pS μ s k :=
      Finset.sum_congr rfl (fun k _ => by ring)
    linarith
  · set i' : Fin K := ⟨i.val - 1, by omega⟩ with hi'
    have hpi : pExt (pS μ s) i.val = pS μ s i' := by
      unfold pExt; rw [dif_neg hi, dif_pos (by omega)]
    have hmeas : (μ {v | i ≤ s v}).toReal = pS μ s i' := by
      unfold pS
      congr 2
      ext v
      simp only [Set.mem_setOf_eq, Fin.le_iff_val_le_val, hi']
      omega
    rw [hmeas]
    have hsplit : ∑ k, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) =
        -(genInv (cdf μ) (1 - pS μ s i') - bid ε i) * pS μ s i' +
          ε * ∑ k : Fin K, (if i.val ≤ k.val then pS μ s k else 0) := by
      have hterm : ∀ k : Fin K, gradP (cdf μ) ε (pS μ s) i k * (0 - pS μ s k) =
          (if k = i' then -(genInv (cdf μ) (1 - pS μ s i') - bid ε i) * pS μ s i' else 0) +
            ε * (if i.val ≤ k.val then pS μ s k else 0) := by
        intro k
        unfold gradP
        rw [hpi]
        by_cases h1 : k.val + 1 < i.val
        · have : k ≠ i' := by intro h; rw [h] at h1; simp [hi'] at h1; omega
          rw [if_pos h1, if_neg this, if_neg (by omega)]; ring
        · by_cases h2 : k.val + 1 = i.val
          · have : k = i' := by ext; simp [hi']; omega
            rw [if_neg h1, if_pos h2, if_pos this, if_neg (by omega), this]; ring
          · have : k ≠ i' := by intro h; rw [h] at h2; simp [hi'] at h2; omega
            rw [if_neg h1, if_neg h2, if_neg this, if_pos (by omega)]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i', if_pos (Finset.mem_univ _),
        Finset.mul_sum]
    rw [hsplit]
    have hy := (pS_mem μ s i').1
    have := mul_genInv_le_myer μ (pS μ s i') hy
    nlinarith

lemma gradP_abs_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hεK : ε ≤ 1 / K) (F : ℝ → ℝ) (p : Fin K → ℝ)
    (i : Fin (K + 1)) (k : Fin K) : |gradP F ε p i k| ≤ 1 := by
  have hK : (K : ℝ) * ε ≤ 1 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · simp [h]
    · have : (0 : ℝ) < K := by exact_mod_cast h
      rw [le_div_iff₀ this] at hεK; linarith
  have hb0 : 0 ≤ bid ε i := by unfold bid; positivity
  have hb1 : bid ε i ≤ 1 := by
    unfold bid
    have : ((i : ℕ) : ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
    nlinarith
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by
      intro h; subst h; exact Fin.elim0 k))
    nlinarith
  have hg := genInv_mem F (1 - pExt p i.val)
  unfold gradP
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
  · rw [abs_le]; constructor <;> linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

/-- A CDF-like function on `[0, 1]`: monotone, right-continuous on `[0, 1)`, `F 0 ≥ 0`, `F 1 = 1`. -/
structure GoodCDF (F : ℝ → ℝ) : Prop where
  mono : MonotoneOn F (Icc 0 1)
  rc : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt F (Ici x) x
  zero_le : 0 ≤ F 0
  one : F 1 = 1

lemma genInv_set_bdd (F : ℝ → ℝ) (u : ℝ) :
    BddBelow {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v} := ⟨0, fun _ hv => hv.1.1⟩

lemma genInv_le_of {F : ℝ → ℝ} {u x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : u ≤ F x) :
    genInv F u ≤ x := csInf_le (genInv_set_bdd F u) ⟨hx, h⟩

lemma le_F_genInv {F : ℝ → ℝ} (hF : GoodCDF F) {u : ℝ} (hu : u ≤ 1) :
    u ≤ F (genInv F u) := by
  set S := {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v}
  have hne : S.Nonempty := ⟨1, ⟨le_rfl.trans' zero_le_one, le_rfl⟩, by rw [hF.one]; exact hu⟩
  have ha : sInf S ∈ Icc (0 : ℝ) 1 := genInv_mem F u
  change u ≤ F (sInf S)
  set a := sInf S
  rcases eq_or_lt_of_le ha.2 with h1 | h1
  · rw [h1, hF.one]; exact hu
  -- F ≥ u on (a, 1]
  have hev : ∀ v ∈ Ioc a 1, u ≤ F v := by
    intro v hv
    obtain ⟨w, hwS, hwv⟩ := exists_lt_of_csInf_lt hne hv.1
    exact hwS.2.trans (hF.mono hwS.1 ⟨by linarith [ha.1, hwS.1.1], hv.2⟩ hwv.le)
  have hc : ContinuousWithinAt F (Ioi a) a := (hF.rc a ⟨ha.1, h1⟩).mono Ioi_subset_Ici_self
  refine ge_of_tendsto hc ?_
  have : Ioc a 1 ∈ nhdsWithin a (Ioi a) := Ioc_mem_nhdsGT h1
  filter_upwards [this] with v hv using hev v hv

lemma genInv_le_iff {F : ℝ → ℝ} (hF : GoodCDF F) {u x : ℝ} (hu : u ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : genInv F u ≤ x ↔ u ≤ F x := by
  constructor
  · intro h
    exact (le_F_genInv hF hu).trans (hF.mono (genInv_mem F u) hx h)
  · exact genInv_le_of hx

lemma lt_genInv_iff {F : ℝ → ℝ} (hF : GoodCDF F) {u x : ℝ} (hu : u ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : x < genInv F u ↔ F x < u := by
  rw [← not_le, genInv_le_iff hF hu hx, not_le]

lemma genInv_mono {F : ℝ → ℝ} (hF : GoodCDF F) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    genInv F a ≤ genInv F b :=
  genInv_le_of (genInv_mem F b) (hab.trans (le_F_genInv hF hb))

lemma genInv_monotoneOn {F : ℝ → ℝ} (hF : GoodCDF F) : MonotoneOn (genInv F) (Iic 1) :=
  fun _ _ _ hb hab => genInv_mono hF hab hb

lemma genInv_zero {F : ℝ → ℝ} (hF : GoodCDF F) : genInv F 0 = 0 :=
  le_antisymm (genInv_le_of ⟨le_rfl, zero_le_one⟩ hF.zero_le) (genInv_mem F 0).1

lemma goodCDF_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    GoodCDF (cdf μ) where
  mono := (monotone_cdf μ).monotoneOn _
  rc := fun x _ => (cdf μ).right_continuous x
  zero_le := cdf_nonneg μ 0
  one := by
    have h1 : μ (Iic 1) = 1 := le_antisymm prob_le_one (hμ ▸ measure_mono Icc_subset_Iic_self)
    have := ofReal_cdf μ 1
    rw [h1] at this
    have h2 := cdf_nonneg μ 1
    rw [← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_eq_ofReal_iff h2 zero_le_one).mp this

lemma measure_compl_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_one_sub measurableSet_Icc, hμ, tsub_self]

lemma ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1 :=
  measure_eq_zero_iff_ae_notMem.mp (measure_compl_Icc μ hμ) |>.mono (fun v hv => by simpa using hv)

/-- The Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev leb01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure leb01 := ⟨by simp [leb01]⟩

lemma aemeasurable_genInv (F : ℝ → ℝ) (hF : GoodCDF F) : AEMeasurable (genInv F) leb01 :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    ((genInv_monotoneOn hF).mono (fun u hu => hu.2.le))

/-- Quantile transform: `F⁻` pushes the Lebesgue measure on `(0, 1)` forward to `μ`. -/
lemma map_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) :
    leb01.map (genInv (cdf μ)) = μ := by
  have hF := goodCDF_cdf μ hμ
  refine (Measure.ext_of_Iic _ _ (fun x => ?_))
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genInv _ hF) measurableSet_Iic,
    Measure.restrict_apply' measurableSet_Ioo]
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      intro h; linarith [(genInv_mem (cdf μ) u).1, h.1]
    have h2 : μ (Iic x) = 0 := measure_mono_null (fun v hv => by
      intro hv'; simp only [mem_Iic] at hv; linarith [hv'.1]) (measure_compl_Icc μ hμ)
    rw [h1, h2, measure_empty]
  rcases lt_or_ge x 1 with hx1 | hx1
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = Ioc 0 (cdf μ x) ∩ Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h, hu⟩
        exact ⟨⟨hu.1, (genInv_le_iff hF hu.2.le ⟨hx, hx1.le⟩).mp h⟩, hu⟩
      · rintro ⟨h, hu⟩
        exact ⟨(genInv_le_iff hF hu.2.le ⟨hx, hx1.le⟩).mpr h.2, hu⟩
    rw [h1, ← ofReal_cdf μ x]
    have hc1 := cdf_le_one μ x
    have hc0 := cdf_nonneg μ x
    rcases eq_or_lt_of_le hc1 with he | hlt
    · rw [he]
      have : Ioc (0 : ℝ) 1 ∩ Ioo 0 1 = Ioo 0 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
        · exact fun h => h.2
        · exact fun h => ⟨⟨h.1, h.2.le⟩, h⟩
      rw [this, Real.volume_Ioo]; simp
    · have : Ioc (0 : ℝ) (cdf μ x) ∩ Ioo 0 1 = Ioc 0 (cdf μ x) := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]; constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, h.1, lt_of_le_of_lt h.2 hlt⟩
      rw [this, Real.volume_Ioc, sub_zero]
  · have h1 : genInv (cdf μ) ⁻¹' Iic x ∩ Ioo 0 1 = Ioo 0 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, and_iff_right_iff_imp]
      intro _; exact (genInv_mem _ u).2.trans hx1
    have h2 : μ (Iic x) = 1 :=
      le_antisymm prob_le_one (hμ ▸ measure_mono (fun v hv => by
        simp only [mem_Iic]; exact hv.2.trans hx1))
    rw [h1, h2, Real.volume_Ioo]; simp

lemma integral_eq_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (g : ℝ → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ v, g v ∂μ = ∫ u in Ioo (0 : ℝ) 1, g (genInv (cdf μ) u) := by
  have hmap := map_genInv μ hμ
  conv_lhs => rw [← hmap]
  rw [integral_map (aemeasurable_genInv _ (goodCDF_cdf μ hμ)) (by rw [hmap]; exact hg)]

lemma measure_eq_genInv (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    μ A = volume (genInv (cdf μ) ⁻¹' A ∩ Ioo 0 1) := by
  conv_lhs => rw [← map_genInv μ hμ]
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_genInv _ (goodCDF_cdf μ hμ)) hA,
    Measure.restrict_apply' measurableSet_Ioo]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

/-! ### The CDF of Example 1 -/

lemma dens_from_eighth {x : ℝ} (hx : 1 / 8 ≤ x) :
    ∫ t in (1 / 8 : ℝ)..x, exDensity t =
      if x ≤ 3 / 4 then 1 - 1 / (8 * x) else if x ≤ 1 then 1 / 3 + 2 * x / 3 else 1 := by
  have hii : ∀ a b : ℝ, IntervalIntegrable exDensity volume a b :=
    fun a b => integrable_exDensity.intervalIntegrable
  split_ifs with h1 h2
  · rw [intervalIntegral_dens_mid le_rfl hx h1]; ring
  · push Not at h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (3 / 4)) (hii (3 / 4) x),
      intervalIntegral_dens_mid le_rfl (by norm_num) le_rfl,
      intervalIntegral_dens_top le_rfl h1.le h2]
    ring
  · push Not at h1 h2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (3 / 4)) (hii (3 / 4) x),
      ← intervalIntegral.integral_add_adjacent_intervals (hii (3 / 4) 1) (hii 1 x),
      intervalIntegral_dens_mid le_rfl (by norm_num) le_rfl,
      intervalIntegral_dens_top le_rfl (by norm_num) le_rfl,
      intervalIntegral_congr_Ioo h2.le (g := fun _ => 0) (fun t ht => exDensity_zero_of_gt ht.1)]
    simp only [intervalIntegral.integral_zero]
    norm_num

lemma exMu_Iic {x : ℝ} (hx : 1 / 8 ≤ x) :
    exMu (Iic x) = ENNReal.ofReal (∫ t in (1 / 8 : ℝ)..x, exDensity t) := by
  rw [← Iic_union_Ioc_eq_Iic hx, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    exMu_Iic_eighth, zero_add, exMu_Ioc hx]

lemma exMu_univ : exMu univ = 1 := by
  rw [← Iic_union_Ioi (a := (1 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    exMu_Ioi_one, add_zero, exMu_Iic (by norm_num), dens_from_eighth (by norm_num)]
  norm_num

instance exMu_prob : IsProbabilityMeasure exMu := ⟨exMu_univ⟩

lemma exMu_Icc : exMu (Icc 0 1) = 1 := by
  refine le_antisymm prob_le_one ?_
  have h1 : exMu (Iic 1) = 1 := by
    rw [exMu_Iic (by norm_num), dens_from_eighth (by norm_num)]; norm_num
  calc (1 : ENNReal) = exMu (Iic 1) := h1.symm
    _ ≤ exMu (Iic (1 / 8) ∪ Icc 0 1) := measure_mono (fun x hx => by
        by_cases h : x ≤ 1 / 8
        · exact Or.inl h
        · exact Or.inr ⟨by push Not at h; linarith, hx⟩)
    _ ≤ exMu (Iic (1 / 8)) + exMu (Icc 0 1) := measure_union_le _ _
    _ = exMu (Icc 0 1) := by rw [exMu_Iic_eighth, zero_add]

lemma exMu_ac : exMu ≪ volume := withDensity_absolutelyContinuous _ _

lemma cdf_exMu {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cdf exMu x = exF x := by
  rw [cdf_eq_real]
  unfold exF
  split_ifs with h1 h2
  · have : exMu (Iic x) = 0 := measure_mono_null (Iic_subset_Iic.mpr h1) exMu_Iic_eighth
    simp [Measure.real, this]
  · push Not at h1
    rw [Measure.real, exMu_Iic h1.le, dens_from_eighth h1.le, if_pos h2.le,
      ENNReal.toReal_ofReal]
    have : 1 / (8 * x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · push Not at h1 h2
    rw [Measure.real, exMu_Iic h1.le, dens_from_eighth h1.le]
    rcases eq_or_lt_of_le h2 with h | h
    · rw [← h]; norm_num
    · rw [if_neg (not_le.mpr h), if_pos hx.2, ENNReal.toReal_ofReal (by linarith)]

lemma myer_exMu : Myer (cdf exMu) = 1 / 8 := by
  unfold Myer
  have himg : (fun r => r * (1 - cdf exMu r)) '' Icc (0 : ℝ) 1 =
      (fun r => r * (1 - exF r)) '' Icc (0 : ℝ) 1 :=
    image_congr (fun r hr => by rw [cdf_exMu hr])
  rw [himg]
  refine IsGreatest.csSup_eq ⟨⟨1 / 8, ⟨by norm_num, by norm_num⟩, by norm_num [exF]⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  simp only
  unfold exF
  split_ifs with h1 h2
  · nlinarith [hr.1]
  · push Not at h1
    have : r * (1 - (1 - 1 / (8 * r))) = 1 / 8 := by field_simp; ring
    linarith
  · push Not at h1 h2
    nlinarith [hr.2]

/-! ### Integrals against `exMu` -/

lemma integrable_exMu (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ v ∈ Icc (0 : ℝ) 1, |g v| ≤ C) : Integrable g exMu := by
  refine (integrable_const C).mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_mem_Icc exMu exMu_Icc] with v hv
  rw [Real.norm_eq_abs]; exact hC v hv

lemma real_Ioi {a : ℝ} : exMu.real (Ioi a) = 1 - cdf exMu a := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]

lemma real_Ioc {a b : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    exMu.real (Ioc a b) = 1 / (8 * a) - 1 / (8 * b) := by
  rw [Measure.real, exMu_Ioc hab, intervalIntegral_dens_mid ha hab hb, ENNReal.toReal_ofReal]
  rw [sub_nonneg, div_le_div_iff₀ (by linarith) (by linarith)]; linarith

lemma setIntegral_affine {a b c : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    ∫ v in Ioc a b, (v - c) ∂exMu = (Real.log b - Real.log a) / 8 + c / (8 * b) - c / (8 * a) := by
  rw [setIntegral_Ioc_exMu hab, intervalIntegral_exDensity_mid ha hab hb, integral_rat (by linarith) hab]

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical
namespace OLOBidRobust

/-! ### Measurable strategies -/

lemma measurableSet_strat {K : ℕ} (s : Strategy K) (hs : Measurable s) (P : Fin (K + 1) → Prop) :
    MeasurableSet {v | P (s v)} :=
  hs (MeasurableSet.of_discrete (s := {n | P n}))

lemma integral_comp_strat (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) (φ : Fin (K + 1) → ℝ) :
    ∫ v, φ (s v) ∂μ = ∑ j, φ j * qS μ s j := by
  have hpt : (fun v => φ (s v)) = fun v => ∑ j, φ j * (if s v = j then (1 : ℝ) else 0) := by
    ext v
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (s v) φ, if_pos (Finset.mem_univ _)]
  rw [hpt, integral_finsetSum _ (fun j _ => (integrable_ite_one μ (fun v => s v = j)
    (measurableSet_strat s hs (fun n => n = j))).const_mul _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul, integral_ite_one μ (fun v => s v = j)
    (measurableSet_strat s hs (fun n => n = j))]
  rfl

lemma qS_nonneg (μ : Measure ℝ) {K : ℕ} (s : Strategy K) (j : Fin (K + 1)) : 0 ≤ qS μ s j :=
  ENNReal.toReal_nonneg

lemma sum_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) : ∑ j, qS μ s j = 1 := by
  have := integral_comp_strat μ s hs (fun _ => 1)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  exact this.symm

lemma qS_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) : qS μ s ∈ QSet K :=
  ⟨qS_nonneg μ s, sum_qS μ s hs⟩

/-! ### Partial sums -/

lemma psum_nonneg {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : 0 ≤ psum q n :=
  Finset.sum_nonneg (fun m _ => hq.1 m)

lemma psum_le_one {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : psum q n ≤ 1 :=
  calc psum q n ≤ ∑ m, q m := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun m _ _ => hq.1 m)
    _ = 1 := hq.2

lemma psum_mem {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (n : ℕ) : psum q n ∈ Icc (0 : ℝ) 1 :=
  ⟨psum_nonneg hq n, psum_le_one hq n⟩

lemma psum_mono {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) {a b : ℕ} (hab : a ≤ b) :
    psum q a ≤ psum q b :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; omega) (fun m _ _ => hq.1 m)

lemma psum_zero {K : ℕ} (q : Fin (K + 1) → ℝ) : psum q 0 = 0 := by
  unfold psum; simp

lemma psum_top {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) : psum q (K + 1) = 1 := by
  unfold psum
  rw [Finset.filter_true_of_mem (fun m _ => m.isLt)]
  exact hq.2

lemma psum_succ {K : ℕ} (q : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    psum q (j.val + 1) = psum q j.val + q j := by
  unfold psum
  have : Finset.univ.filter (fun m : Fin (K + 1) => m.val < j.val + 1) =
      insert j (Finset.univ.filter (fun m : Fin (K + 1) => m.val < j.val)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · rw [h]; omega
      · omega
  rw [this, Finset.sum_insert (by simp), add_comm]

/-- `∑_{j ≥ i} q_j = 1 − ∑_{j < i} q_j`. -/
lemma sum_ge_eq {K : ℕ} {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), q j = 1 - psum q i.val := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (K + 1) => i ≤ j) q
  rw [hq.2] at h
  unfold psum
  have : Finset.univ.filter (fun j : Fin (K + 1) => ¬ i ≤ j) =
      Finset.univ.filter (fun m : Fin (K + 1) => m.val < i.val) :=
    Finset.filter_congr (fun m _ => by rw [Fin.le_iff_val_le_val]; omega)
  rw [this] at h; linarith

lemma one_sub_psum_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {K : ℕ} (s : Strategy K)
    (hs : Measurable s) (i : Fin (K + 1)) :
    1 - psum (qS μ s) i.val = (μ {v | i ≤ s v}).toReal := by
  rw [← sum_ge_eq (qS_mem μ s hs) i, ← integral_ite_one μ (fun v => i ≤ s v)
    (measurableSet_strat s hs (fun n => i ≤ n))]
  have := integral_comp_strat μ s hs (fun j => if i ≤ j then 1 else 0)
  rw [this, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-! ### The utility of a measurable strategy -/

lemma integrable_indicator_id (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    Integrable (fun v => A.indicator id v) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ ?_
  · exact (measurable_id.indicator hA).aestronglyMeasurable
  · filter_upwards [ae_mem_Icc μ hμ] with v hv
    by_cases h : v ∈ A
    · simp [Set.indicator_of_mem h, abs_of_nonneg hv.1, hv.2]
    · simp [Set.indicator_of_notMem h]

lemma uSb_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i = ∫ v, {v | i ≤ s v}.indicator id v ∂μ -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * qS μ s j := by
  unfold uSb
  simp only [bid_le_iff hε]
  set φ : Fin (K + 1) → ℝ := fun j => if i ≤ j then bid ε j else 0 with hφ
  have hpt : (fun v => if i ≤ s v then v - bid ε (s v) else 0) =
      fun v => {v | i ≤ s v}.indicator id v - φ (s v) := by
    ext v
    by_cases h : i ≤ s v
    · simp [Set.indicator_of_mem (show v ∈ {v | i ≤ s v} from h), hφ, h]
    · simp [Set.indicator_of_notMem (show v ∉ {v | i ≤ s v} from h), hφ, h]
  have h1 := integrable_indicator_id μ hμ _ (measurableSet_strat s hs (fun n => i ≤ n))
  have h2 : Integrable (fun v => φ (s v)) μ := by
    refine (integrable_const (∑ j : Fin (K + 1), |φ j|)).mono' ?_ ?_
    · exact ((measurable_of_countable φ).comp hs).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun v => ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |φ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ (s v))
  rw [hpt, integral_sub h1 h2, integral_comp_strat μ s hs φ, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by simp only [hφ]; split_ifs <;> simp)

lemma revSb_eq_qS (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    RevSb μ ε s i = RevQb ε (qS μ s) i := by
  unfold RevSb RevQb
  simp only [bid_le_iff hε]
  rw [integral_comp_strat μ s hs (fun j => if i ≤ j then bid ε j else 0), Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-! ### Top-quantile bound (rearrangement) -/

lemma genInv_eq_zero_of_one_lt {F : ℝ → ℝ} (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1) {u : ℝ}
    (hu : 1 < u) : genInv F u = 0 := by
  unfold genInv
  have : {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ u ≤ F v} = ∅ := by
    ext v; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hv; linarith [hle v hv]
  rw [this, Real.sInf_empty]

lemma measurable_genInv {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1) :
    Measurable (genInv F) := by
  have hmono : Monotone (fun u => genInv F (min u 1)) := fun a b hab =>
    genInv_mono hF (min_le_min_right 1 hab) (min_le_right _ _)
  have : genInv F = fun u => if u ≤ 1 then genInv F (min u 1) else 0 := by
    ext u
    by_cases hu : u ≤ 1
    · rw [if_pos hu, min_eq_left hu]
    · rw [if_neg hu]
      exact genInv_eq_zero_of_one_lt hle (not_le.mp hu)
  rw [this]
  exact Measurable.ite (p := fun u : ℝ => u ≤ 1) measurableSet_Iic hmono.measurable measurable_const

lemma integrableOn_genInv {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1)
    (S : Set ℝ) (hS : S ⊆ Ioo 0 1) : IntegrableOn (genInv F) S volume := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hS).trans_lt measure_Ioo_lt_top⟩
  refine (integrable_const (1 : ℝ)).mono' (measurable_genInv hF hle).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have := genInv_mem F u
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- Among sets of Lebesgue measure `m` in `(0, 1)`, the integral of the non-decreasing `F⁻` is
largest on the top interval `(1 − m, 1)`. -/
lemma setIntegral_genInv_le {F : ℝ → ℝ} (hF : GoodCDF F) (hle : ∀ v ∈ Icc (0 : ℝ) 1, F v ≤ 1)
    (B : Set ℝ) (hB : MeasurableSet B) (hB01 : B ⊆ Ioo 0 1) :
    ∫ u in B, genInv F u ≤ ∫ u in Ioo (1 - volume.real B) 1, genInv F u := by
  set f := genInv F
  set m := volume.real B
  set c := 1 - m
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hm1 : m ≤ 1 := by
    have := measureReal_mono (μ := volume) hB01 (measure_Ioo_lt_top.ne)
    rw [Real.volume_real_Ioo] at this; simpa using this
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hc1 : c ≤ 1 := by simp only [c]; linarith
  set C := Ioo c 1
  have hC01 : C ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_le_of_lt hc0 hu.1, hu.2⟩
  have hvC : volume.real C = m := by
    simp only [C, Real.volume_real_Ioo]; rw [max_eq_left (by simp only [c]; linarith)]; ring
  have hiB := integrableOn_genInv hF hle B hB01
  have hiC := integrableOn_genInv hF hle C hC01
  have h1 := integral_inter_add_sdiff (μ := volume) (f := f) (s := B) (t := C) measurableSet_Ioo hiB
  have h2 := integral_inter_add_sdiff (μ := volume) (f := f) (s := C) (t := B) hB hiC
  have hd1 := measureReal_inter_add_sdiff (μ := volume) (s := B) (t := C) measurableSet_Ioo
    ((measure_mono hB01).trans_lt measure_Ioo_lt_top).ne
  have hd2 := measureReal_inter_add_sdiff (μ := volume) (s := C) (t := B) hB
    (measure_Ioo_lt_top).ne
  have hdeq : volume.real (B \ C) = volume.real (C \ B) := by
    rw [inter_comm] at hd2; linarith
  have hfc := genInv_mem F c
  have hle1 : ∫ u in B \ C, f u ≤ ∫ u in B \ C, f c := by
    refine setIntegral_mono_on (hiB.mono_set diff_subset) (integrableOn_const ?_) (hB.diff measurableSet_Ioo) ?_
    · exact ((measure_mono (diff_subset.trans hB01)).trans_lt measure_Ioo_lt_top).ne
    · intro u hu
      have hu01 := hB01 hu.1
      have : u ≤ c := by
        by_contra h; exact hu.2 ⟨not_le.mp h, hu01.2⟩
      exact genInv_mono hF this hc1
  have hle2 : ∫ u in C \ B, f c ≤ ∫ u in C \ B, f u := by
    refine setIntegral_mono_on (integrableOn_const ?_) (hiC.mono_set diff_subset)
      (measurableSet_Ioo.diff hB) ?_
    · exact ((measure_mono (diff_subset.trans hC01)).trans_lt measure_Ioo_lt_top).ne
    · intro u hu
      exact genInv_mono hF hu.1.1.le hu.1.2.le
  rw [setIntegral_const, smul_eq_mul] at hle1 hle2
  rw [hdeq] at hle1
  rw [inter_comm] at h2
  nlinarith

/-- The top-quantile bound: `∫_A v dμ ≤ ∫_{1 − μ(A)}^1 F⁻`. -/
lemma integral_top_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ∫ v, A.indicator id v ∂μ ≤
      ∫ u in (1 - (μ A).toReal)..1, genInv (cdf μ) u := by
  have hF := goodCDF_cdf μ hμ
  have hle : ∀ v ∈ Icc (0 : ℝ) 1, cdf μ v ≤ 1 := fun v _ => cdf_le_one μ v
  have hmeas := measurable_genInv hF hle
  rw [integral_eq_genInv μ hμ _ (measurable_id.indicator hA).aestronglyMeasurable]
  set f := genInv (cdf μ)
  have : (fun u => A.indicator id (f u)) = (f ⁻¹' A).indicator f := by
    ext u
    by_cases h : f u ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ f ⁻¹' A from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show u ∉ f ⁻¹' A from h)]
  rw [this, setIntegral_indicator (hmeas hA)]
  have hB : MeasurableSet (Ioo 0 1 ∩ f ⁻¹' A) := measurableSet_Ioo.inter (hmeas hA)
  have hvol : volume.real (Ioo 0 1 ∩ f ⁻¹' A) = (μ A).toReal := by
    rw [measure_eq_genInv μ hμ A hA, inter_comm]; rfl
  have := setIntegral_genInv_le hF hle _ hB inter_subset_left
  rw [hvol] at this
  refine this.trans (le_of_eq ?_)
  have h1 : 1 - (μ A).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := μ A)]
  rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo]

/-- Rearrangement: every measurable strategy is dominated by the formulation (5) at its bidding
probabilities. -/
lemma uSb_le_uQb (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) {ε : ℝ}
    (hε : 0 < ε) {K : ℕ} (s : Strategy K) (hs : Measurable s) (i : Fin (K + 1)) :
    uSb μ ε s i ≤ uQb (cdf μ) ε (qS μ s) i := by
  rw [uSb_eq μ hμ hε s hs i]
  unfold uQb
  have := integral_top_le μ hμ _ (measurableSet_strat s hs (fun n => i ≤ n))
  rw [← one_sub_psum_qS μ s hs i, sub_sub_cancel] at this
  linarith

/-! ### Supergradient of (5) -/

lemma intervalIntegrable_genInv {F : ℝ → ℝ} (hF : GoodCDF F) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    IntervalIntegrable (genInv F) volume a b :=
  ((genInv_monotoneOn hF).mono (fun u hu => by
    rcases hu with ⟨_, h2⟩; exact (h2.trans (max_le ha hb)))).intervalIntegrable

lemma integral_genInv_diff_le {F : ℝ → ℝ} (hF : GoodCDF F) {S S' : ℝ} (hS : S ∈ Icc (0 : ℝ) 1)
    (hS' : S' ∈ Icc (0 : ℝ) 1) :
    (∫ u in S'..1, genInv F u) - (∫ u in S..1, genInv F u) ≤ genInv F S * (S - S') := by
  have hsub := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_genInv hF (a := S') (b := 1) hS'.2 le_rfl)
    (intervalIntegrable_genInv hF hS'.2 hS.2)
  -- ∫_{S'}^1 - ∫_{S'}^S = ∫_S^1
  have h3 : (∫ u in S'..1, genInv F u) - (∫ u in S..1, genInv F u) = ∫ u in S'..S, genInv F u := by
    linarith
  rw [h3]
  rcases le_total S' S with h | h
  · have := intervalIntegral.integral_mono_on h (intervalIntegrable_genInv hF hS'.2 hS.2)
      intervalIntegrable_const (fun u hu => genInv_mono hF hu.2 hS.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on h intervalIntegrable_const
      (intervalIntegrable_genInv hF hS.2 hS'.2) (fun u hu => genInv_mono hF hu.1 (hu.2.trans hS'.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

lemma sum_gradQ_mul {F : ℝ → ℝ} {ε : ℝ} {K : ℕ} (q : Fin (K + 1) → ℝ) (i : Fin (K + 1))
    (x : Fin (K + 1) → ℝ) :
    ∑ j, gradQ F ε q i j * x j = genInv F (psum q i.val) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), x j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * x j := by
  unfold gradQ
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : i ≤ j
  · rw [if_neg (by rw [Fin.le_iff_val_le_val] at h; omega), if_pos h]; ring
  · rw [if_pos (by rw [Fin.le_iff_val_le_val] at h; omega), if_neg h]; ring

lemma supergrad {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} {q q' : Fin (K + 1) → ℝ}
    (hq : q ∈ QSet K) (hq' : q' ∈ QSet K) (i : Fin (K + 1)) :
    uQb F ε q' i ≤ uQb F ε q i + ∑ j, gradQ F ε q i j * (q' j - q j) := by
  rw [sum_gradQ_mul]
  unfold uQb
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), (q' j - q j) =
      psum q i.val - psum q' i.val := by
    rw [Finset.sum_sub_distrib, sum_ge_eq hq', sum_ge_eq hq]; ring
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * (q' j - q j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q' j -
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, h2]
  have := integral_genInv_diff_le hF (psum_mem hq i.val) (psum_mem hq' i.val)
  linarith

/-! ### Revenue identity -/

lemma gradQ_zero {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) : gradQ F ε q i 0 = 0 := by
  unfold gradQ
  split_ifs with h
  · rfl
  · have : i.val = 0 := by simp only [Fin.val_zero] at h; omega
    rw [this, psum_zero, genInv_zero hF]; simp [bid]

lemma sum_gradQ_single {F : ℝ → ℝ} (hF : GoodCDF F) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) (x : Fin (K + 1) → ℝ) :
    ∑ j, gradQ F ε q i j * ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - x j) =
      -∑ j, gradQ F ε q i j * x j := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have : ∑ j, gradQ F ε q i j * (Pi.single 0 1 : Fin (K + 1) → ℝ) j = 0 := by
    rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · simp [gradQ_zero hF]
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  rw [this]; ring

/-- `Rev(q | b_i) + ⟨∇u(q | F, b_i), q⟩ = F⁻(S_i)(1 − S_i) ≤ Myer(F)`. -/
lemma revQb_add_grad_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) {K : ℕ}
    {q : Fin (K + 1) → ℝ} (hq : q ∈ QSet K) (i : Fin (K + 1)) :
    RevQb ε q i + ∑ j, gradQ (cdf μ) ε q i j * q j ≤ Myer (cdf μ) := by
  rw [sum_gradQ_mul, sum_ge_eq hq]
  unfold RevQb
  have h := mul_genInv_le_myer μ (1 - psum q i.val) (by linarith [psum_le_one hq i.val])
  rw [sub_sub_cancel] at h
  linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

/-! ### Rounds, counts and strategies of the proof of Theorem 3 -/

/-- Number of rounds with `h_t = 1/4`. -/
noncomputable def n2c (T : ℕ) : ℕ := (Finset.univ.filter (fun t : Fin T => 2 * (t.val + 1) ≤ T)).card
/-- Number of rounds with `h_t = 1/8`. -/
noncomputable def n1c (T : ℕ) : ℕ := (Finset.univ.filter (fun t : Fin T => ¬ 2 * (t.val + 1) ≤ T)).card

lemma n2c_eq (T : ℕ) : n2c T = T / 2 := by
  unfold n2c
  have : (Finset.univ.filter (fun t : Fin T => 2 * (t.val + 1) ≤ T)).map Fin.valEmbedding =
      Finset.range (T / 2) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩; omega
    · intro h; exact ⟨⟨k, by omega⟩, by simp only; omega, rfl⟩
  rw [← Finset.card_map, this, Finset.card_range]

lemma n1c_add (T : ℕ) : n1c T + n2c T = T := by
  unfold n1c n2c
  rw [add_comm, Finset.card_filter_add_card_filter_not]; simp

lemma sum_cond (T : ℕ) (X Y : ℝ) :
    ∑ t : Fin T, (if 2 * (t.val + 1) ≤ T then X else Y) = n2c T * X + n1c T * Y := by
  rw [Finset.sum_ite]; simp [n2c, n1c]

lemma eseq_exSeqLaw (T : ℕ) (X : (Fin T → Fin 3) → ℝ) : Eseq (exSeqLaw T) X = X (exSeq T) := by
  unfold Eseq exSeqLaw
  simp

/-- First-half strategy: bid `0` below `1/4`, `1/4` above. -/
noncomputable def sA : Strategy 2 := fun v => if v ≤ 1 / 4 then 0 else 2
/-- Second-half strategy: bid `1/8` below `1/2`, `1/4` above. -/
noncomputable def sB : Strategy 2 := fun v => if v ≤ 1 / 2 then 1 else 2

lemma exStrat_eq (T : ℕ) (t : Fin T) : exStrat T t = if 2 * (t.val + 1) ≤ T then sA else sB := by
  unfold exStrat; split_ifs <;> rfl

lemma exSeq_eq (T : ℕ) (t : Fin T) : exSeq T t = if 2 * (t.val + 1) ≤ T then 2 else 1 := rfl

lemma bid0 : bid (1 / 8 : ℝ) (0 : Fin 3) = 0 := by simp [bid]
lemma bid1 : bid (1 / 8 : ℝ) (1 : Fin 3) = 1 / 8 := by simp [bid]
lemma bid2 : bid (1 / 8 : ℝ) (2 : Fin 3) = 1 / 4 := by norm_num [bid]

/-- The per-round utility integrand. -/
noncomputable def wt (h j : Fin 3) (v : ℝ) : ℝ :=
  if bid (1 / 8 : ℝ) h ≤ bid (1 / 8 : ℝ) j then v - bid (1 / 8 : ℝ) j else 0

lemma measurable_wt (h : Fin 3) (s : Strategy 2) (hs : Measurable s) :
    Measurable (fun v => wt h (s v) v) := by
  unfold wt
  refine Measurable.ite (measurableSet_strat s hs (fun n => bid (1 / 8 : ℝ) h ≤ bid (1 / 8 : ℝ) n))
    (measurable_id.sub ((measurable_of_countable (fun j : Fin 3 => bid (1 / 8 : ℝ) j)).comp hs))
    measurable_const

lemma abs_wt_le (h j : Fin 3) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : |wt h j v| ≤ 1 := by
  unfold wt
  have hb0 : 0 ≤ bid (1 / 8 : ℝ) j := by unfold bid; positivity
  have hb1 : bid (1 / 8 : ℝ) j ≤ 1 := by
    unfold bid
    have : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (Nat.lt_succ_iff.mp j.isLt)
    nlinarith
  split_ifs
  · rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  · simp

lemma integrable_wt (h : Fin 3) (s : Strategy 2) (hs : Measurable s) :
    Integrable (fun v => wt h (s v) v) exMu :=
  integrable_exMu _ (measurable_wt h s hs) 1 (fun v hv => abs_wt_le h (s v) hv)

lemma uSb_eq_wt (s : Strategy 2) (h : Fin 3) : uSb exMu (1 / 8) s h = ∫ v, wt h (s v) v ∂exMu := rfl

lemma measurable_sA : Measurable sA :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const
lemma measurable_sB : Measurable sB :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma wt20 (v : ℝ) : wt 2 0 v = 0 := by unfold wt; rw [bid2, bid0]; norm_num
lemma wt21 (v : ℝ) : wt 2 1 v = 0 := by unfold wt; rw [bid2, bid1]; norm_num
lemma wt22 (v : ℝ) : wt 2 2 v = v - 1 / 4 := by unfold wt; rw [bid2]; norm_num
lemma wt10 (v : ℝ) : wt 1 0 v = 0 := by unfold wt; rw [bid1, bid0]; norm_num
lemma wt11 (v : ℝ) : wt 1 1 v = v - 1 / 8 := by unfold wt; rw [bid1]; norm_num
lemma wt12 (v : ℝ) : wt 1 2 v = v - 1 / 4 := by unfold wt; rw [bid1, bid2]; norm_num

lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

/-- `ψ_A(v) = u` of `s_A` against `1/4`. -/
lemma wtA (v : ℝ) : wt 2 (sA v) v = if v ≤ 1 / 4 then 0 else v - 1 / 4 := by
  unfold sA; split_ifs
  · exact wt20 v
  · exact wt22 v

lemma wtB (v : ℝ) : wt 1 (sB v) v = if v ≤ 1 / 2 then v - 1 / 8 else v - 1 / 4 := by
  unfold sB; split_ifs
  · exact wt11 v
  · exact wt12 v

/-! ### The benchmark bound -/

/-- `M(v) = max_j ∑_t u_t(j, v)`. -/
noncomputable def Mfun (a b : ℝ) (v : ℝ) : ℝ := max 0 (max (a * (v - 1 / 8)) (b * (v - 1 / 4)))

lemma sum_wt_le (T : ℕ) (j : Fin 3) (v : ℝ) :
    ∑ t : Fin T, wt (exSeq T t) j v ≤ Mfun (n1c T) (n1c T + n2c T) v := by
  have : ∑ t : Fin T, wt (exSeq T t) j v = n2c T * wt 2 j v + n1c T * wt 1 j v := by
    rw [← sum_cond]; exact Finset.sum_congr rfl (fun t _ => by rw [exSeq_eq]; split_ifs <;> rfl)
  rw [this]
  unfold Mfun
  have hn1 : (0 : ℝ) ≤ n1c T := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ n2c T := Nat.cast_nonneg _
  rcases fin3_cases j with rfl | rfl | rfl
  · rw [wt20, wt10]; simp
  · rw [wt21, wt11]; simp only [mul_zero, zero_add]
    exact le_max_of_le_right (le_max_left _ _)
  · rw [wt22, wt12]
    refine le_max_of_le_right (le_max_of_le_right (le_of_eq ?_))
    ring

lemma integrable_Mfun (a b : ℝ) : Integrable (Mfun a b) exMu := by
  refine integrable_exMu _ ?_ (|a| + |b|) (fun v hv => ?_)
  · unfold Mfun; fun_prop
  · unfold Mfun
    rw [abs_of_nonneg (le_max_left _ _)]
    refine max_le (by positivity) (max_le ?_ ?_)
    · calc a * (v - 1 / 8) ≤ |a * (v - 1 / 8)| := le_abs_self _
        _ = |a| * |v - 1 / 8| := abs_mul _ _
        _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2])
            (abs_nonneg _)
        _ ≤ |a| + |b| := by linarith [abs_nonneg b]
    · calc b * (v - 1 / 4) ≤ |b * (v - 1 / 4)| := le_abs_self _
        _ = |b| * |v - 1 / 4| := abs_mul _ _
        _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2])
            (abs_nonneg _)
        _ ≤ |a| + |b| := by linarith [abs_nonneg a]

lemma bench_le (T : ℕ) (s : Strategy 2) (hs : Measurable s) :
    ∑ t : Fin T, uSb exMu (1 / 8) s (exSeq T t) ≤ ∫ v, Mfun (n1c T) (n1c T + n2c T) v ∂exMu := by
  simp only [uSb_eq_wt]
  rw [← integral_finsetSum _ (fun t _ => integrable_wt _ s hs)]
  exact integral_mono (integrable_finsetSum _ (fun t _ => integrable_wt _ s hs))
    (integrable_Mfun _ _) (fun v => sum_wt_le T (s v) v)

lemma alg_util (T : ℕ) :
    ∑ t : Fin T, uSb exMu (1 / 8) (exStrat T t) (exSeq T t) =
      n2c T * ∫ v, wt 2 (sA v) v ∂exMu + n1c T * ∫ v, wt 1 (sB v) v ∂exMu := by
  rw [← sum_cond]
  exact Finset.sum_congr rfl (fun t _ => by rw [exStrat_eq, exSeq_eq]; split_ifs <;> rfl)

/-! ### Pointwise comparison -/

/-- `g₂ = M₂ − ψ_A − ψ_B` (a.e.). -/
noncomputable def g2 (v : ℝ) : ℝ :=
  -(Ioc (1 / 4 : ℝ) (3 / 8)).indicator (fun v => v - 1 / 4) v - (Ioc (3 / 8 : ℝ) (1 / 2)).indicator (fun _ => 1 / 8) v
/-- `g₃ = M₃ − ψ_A − 2ψ_B` (a.e.). -/
noncomputable def g3 (v : ℝ) : ℝ := -(Ioc (1 / 4 : ℝ) (1 / 2)).indicator (fun v => v - 1 / 4) v

lemma max3_le {a b d : ℝ} (h0 : 0 ≤ d) (ha : a ≤ d) (hb : b ≤ d) : max 0 (max a b) ≤ d :=
  max_le h0 (max_le ha hb)

lemma pt2 {v : ℝ} (hv : 1 / 8 < v) :
    Mfun 1 2 v - wt 2 (sA v) v - wt 1 (sB v) v ≤ g2 v := by
  rw [wtA, wtB]
  unfold Mfun g2
  simp only [Set.indicator, mem_Ioc, one_mul]
  rw [sub_sub, sub_le_iff_le_add]
  split_ifs <;> (refine max3_le ?_ ?_ ?_ <;> linarith)

lemma pt3 {v : ℝ} (hv : 1 / 8 < v) :
    Mfun 2 3 v - wt 2 (sA v) v - 2 * wt 1 (sB v) v ≤ g3 v := by
  rw [wtA, wtB]
  unfold Mfun g3
  simp only [Set.indicator, mem_Ioc]
  rw [sub_sub, sub_le_iff_le_add]
  split_ifs <;> (refine max3_le ?_ ?_ ?_ <;> linarith)

lemma Mfun_nonneg (a b v : ℝ) : 0 ≤ Mfun a b v := le_max_left _ _

lemma Mfun_even (m v : ℝ) (hm : 0 ≤ m) : Mfun m (m + m) v ≤ m * Mfun 1 2 v := by
  unfold Mfun
  refine max3_le (mul_nonneg hm (le_max_left _ _)) ?_ ?_
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_max_left _ _)) hm)
  · exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (le_max_of_le_right (le_max_right _ _)) hm)

lemma Mfun_odd (m v : ℝ) (hm : 1 ≤ m) :
    Mfun (m + 1) (m + 1 + m) v ≤ (m - 1) * Mfun 1 2 v + Mfun 2 3 v := by
  have h1 : 0 ≤ m - 1 := by linarith
  have hA := Mfun_nonneg 1 2 v
  have hB := Mfun_nonneg 2 3 v
  unfold Mfun at *
  refine max3_le (by positivity) ?_ ?_
  · have e1 : 1 * (v - 1 / 8) ≤ max 0 (max (1 * (v - 1 / 8)) (2 * (v - 1 / 4))) :=
      le_max_of_le_right (le_max_left _ _)
    have e2 : 2 * (v - 1 / 8) ≤ max 0 (max (2 * (v - 1 / 8)) (3 * (v - 1 / 4))) :=
      le_max_of_le_right (le_max_left _ _)
    nlinarith
  · have e1 : 2 * (v - 1 / 4) ≤ max 0 (max (1 * (v - 1 / 8)) (2 * (v - 1 / 4))) :=
      le_max_of_le_right (le_max_right _ _)
    have e2 : 3 * (v - 1 / 4) ≤ max 0 (max (2 * (v - 1 / 8)) (3 * (v - 1 / 4))) :=
      le_max_of_le_right (le_max_right _ _)
    nlinarith

/-! ### The integrals of `g₂` and `g₃` -/

lemma integrable_ind_affine (a b c : ℝ) :
    Integrable (fun v => (Ioc a b).indicator (fun v => v - c) v) exMu := by
  refine integrable_exMu _ ((measurable_id.sub measurable_const).indicator measurableSet_Ioc)
    (1 + |c|) (fun v hv => ?_)
  by_cases h : v ∈ Ioc a b
  · rw [Set.indicator_of_mem h]
    calc |v - c| ≤ |v| + |c| := abs_sub _ _
      _ ≤ 1 + |c| := by rw [abs_of_nonneg hv.1]; linarith [hv.2]
  · rw [Set.indicator_of_notMem h]; simp; positivity

lemma integral_ind_affine {a b c : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    ∫ v, (Ioc a b).indicator (fun v => v - c) v ∂exMu =
      (Real.log b - Real.log a) / 8 + c / (8 * b) - c / (8 * a) := by
  rw [integral_indicator measurableSet_Ioc, setIntegral_affine ha hab hb]

lemma integrable_ind_const (a b c : ℝ) :
    Integrable (fun v => (Ioc a b).indicator (fun _ => c) v) exMu :=
  (integrable_const c).indicator measurableSet_Ioc

lemma integral_ind_const {a b c : ℝ} (ha : 1 / 8 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 4) :
    ∫ v, (Ioc a b).indicator (fun _ => c) v ∂exMu = c * (1 / (8 * a) - 1 / (8 * b)) := by
  rw [integral_indicator_const _ measurableSet_Ioc, real_Ioc ha hab hb, smul_eq_mul, mul_comm]

lemma integrable_g2 : Integrable g2 exMu :=
  ((integrable_ind_affine _ _ _).neg.sub (integrable_ind_const _ _ _))

lemma integrable_g3 : Integrable g3 exMu := (integrable_ind_affine _ _ _).neg

lemma integral_g2 : ∫ v, g2 v ∂exMu = -(Real.log (3 / 2)) / 8 + 1 / 32 := by
  unfold g2
  have h1 : Integrable (fun v => -(Ioc (1 / 4 : ℝ) (3 / 8)).indicator (fun v => v - 1 / 4) v) exMu :=
    (integrable_ind_affine _ _ _).neg
  rw [integral_sub h1 (integrable_ind_const _ _ _), integral_neg,
    integral_ind_affine (by norm_num) (by norm_num) (by norm_num),
    integral_ind_const (by norm_num) (by norm_num) (by norm_num)]
  have : Real.log (3 / 8) - Real.log (1 / 4) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [this]; ring

lemma integral_g3 : ∫ v, g3 v ∂exMu = -(Real.log 2) / 8 + 1 / 16 := by
  unfold g3
  rw [integral_neg, integral_ind_affine (by norm_num) (by norm_num) (by norm_num)]
  have : Real.log (1 / 2) - Real.log (1 / 4) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [this]; ring

lemma D2_le : -(Real.log (3 / 2)) / 8 + 1 / 32 ≤ -(18 / 1000) := by
  have h3 := Real.log_three_gt_d9
  have h2 := Real.log_two_lt_d9
  have : Real.log (3 / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  rw [this]; norm_num at h3 h2 ⊢; linarith

lemma D3_le : -(Real.log 2) / 8 + 1 / 16 ≤ -(24 / 1000) := by
  have h2 := Real.log_two_gt_d9
  norm_num at h2 ⊢; linarith

end OLOBidRobust



set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
namespace OLOBidRobust

lemma step_monoLC {θ : ℝ} (hθ : 0 < θ) (j1 j2 : Fin 3) (h12 : j1 ≤ j2) :
    IsMonoLC (1 / 8) (fun v : ℝ => if v ≤ θ then j1 else j2) := by
  refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const, ?_, ?_⟩
  · intro v _ w _ hvw
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact h12
    · exact absurd (hvw.trans h2) h1
    · exact le_rfl
  · intro v _
    by_cases hv : v ≤ θ
    · refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => bid (1 / 8 : ℝ) j1) (Iio v) v).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simp only [mem_Iio] at hw
        rw [if_pos (hw.le.trans hv)]
      · simp only; rw [if_pos hv]
    · push Not at hv
      refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => bid (1 / 8 : ℝ) j2) (Iio v) v).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT hv] with w hw
        rw [if_neg (not_le.mpr hw.1)]
      · simp only; rw [if_neg (not_le.mpr hv)]

lemma regret_le_int (T : ℕ) :
    Regret exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) ≤
      ∫ v, (Mfun (n1c T) (n1c T + n2c T) v - n2c T * wt 2 (sA v) v - n1c T * wt 1 (sB v) v) ∂exMu := by
  unfold Regret
  simp only [eseq_exSeqLaw]
  have hne : Nonempty {s : Strategy 2 // Measurable s} := ⟨⟨fun _ => 0, measurable_const⟩⟩
  have hsup : (⨆ s : {s : Strategy 2 // Measurable s}, ∑ t, uSb exMu (1 / 8) s.1 (exSeq T t)) ≤
      ∫ v, Mfun (n1c T) (n1c T + n2c T) v ∂exMu :=
    ciSup_le (fun s => bench_le T s.1 s.2)
  rw [alg_util]
  have hA := integrable_wt 2 sA measurable_sA
  have hB := integrable_wt 1 sB measurable_sB
  have i1 : Integrable (fun v => Mfun (n1c T) (n1c T + n2c T) v - n2c T * wt 2 (sA v) v) exMu :=
    (integrable_Mfun _ _).sub (hA.const_mul _)
  have i2 : Integrable (fun v => (n1c T : ℝ) * wt 1 (sB v) v) exMu := hB.const_mul _
  have i3 : Integrable (fun v => (n2c T : ℝ) * wt 2 (sA v) v) exMu := hA.const_mul _
  rw [integral_sub i1 i2, integral_sub (integrable_Mfun _ _) i3, integral_const_mul, integral_const_mul]
  linarith

lemma ae_gt_eighth : ∀ᵐ v ∂exMu, 1 / 8 < v := by
  have := measure_eq_zero_iff_ae_notMem.mp exMu_Iic_eighth
  filter_upwards [this] with v hv
  simpa using hv

lemma regret_even (m : ℕ) :
    Regret exMu (1 / 8) (exSeqLaw (2 * m)) (fun t _ => exStrat (2 * m) t) ≤
      m * (-(Real.log (3 / 2)) / 8 + 1 / 32) := by
  have hn2 : n2c (2 * m) = m := by rw [n2c_eq]; omega
  have hn1 : n1c (2 * m) = m := by have := n1c_add (2 * m); omega
  refine (regret_le_int _).trans ?_
  rw [hn1, hn2, ← integral_g2, ← integral_const_mul]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine integral_mono_ae ?_ (integrable_g2.const_mul _) ?_
  · exact ((integrable_Mfun _ _).sub ((integrable_wt 2 sA measurable_sA).const_mul _)).sub
      ((integrable_wt 1 sB measurable_sB).const_mul _)
  · filter_upwards [ae_gt_eighth] with v hv
    have h1 := Mfun_even (m : ℝ) v hm
    have h2 := mul_le_mul_of_nonneg_left (pt2 hv) hm
    nlinarith

lemma regret_odd (m : ℕ) (hm : 1 ≤ m) :
    Regret exMu (1 / 8) (exSeqLaw (2 * m + 1)) (fun t _ => exStrat (2 * m + 1) t) ≤
      (m - 1) * (-(Real.log (3 / 2)) / 8 + 1 / 32) + (-(Real.log 2) / 8 + 1 / 16) := by
  have hn2 : n2c (2 * m + 1) = m := by rw [n2c_eq]; omega
  have hn1 : n1c (2 * m + 1) = m + 1 := by have := n1c_add (2 * m + 1); omega
  refine (regret_le_int _).trans ?_
  rw [hn1, hn2, ← integral_g2, ← integral_g3, ← integral_const_mul,
    ← integral_add (integrable_g2.const_mul _) integrable_g3]
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine integral_mono_ae ?_ ((integrable_g2.const_mul _).add integrable_g3) ?_
  · exact ((integrable_Mfun _ _).sub ((integrable_wt 2 sA measurable_sA).const_mul _)).sub
      ((integrable_wt 1 sB measurable_sB).const_mul _)
  · filter_upwards [ae_gt_eighth] with v hv
    have h1 := Mfun_odd (m : ℝ) v hmr
    have h2 := mul_le_mul_of_nonneg_left (pt2 hv) (by linarith : (0 : ℝ) ≤ m - 1)
    have h3 := pt3 hv
    push_cast
    nlinarith

lemma revA : RevSb exMu (1 / 8) sA 2 = 1 / 8 := by
  unfold RevSb
  have : (fun v => if bid (1 / 8 : ℝ) (2 : Fin 3) ≤ bid (1 / 8) (sA v) then bid (1 / 8 : ℝ) (sA v) else 0)
      = (Ioi (1 / 4 : ℝ)).indicator (fun _ => 1 / 4) := by
    ext v; unfold sA
    by_cases h : v ≤ 1 / 4
    · rw [if_pos h, Set.indicator_of_notMem (show v ∉ Ioi (1 / 4 : ℝ) from not_lt.mpr h), bid2, bid0]
      norm_num
    · rw [if_neg h, Set.indicator_of_mem (show v ∈ Ioi (1 / 4 : ℝ) from not_le.mp h), bid2]
      norm_num
  rw [this, integral_indicator_const _ measurableSet_Ioi, real_Ioi, cdf_exMu ⟨by norm_num, by norm_num⟩]
  norm_num [exF]

lemma revB : RevSb exMu (1 / 8) sB 1 = 5 / 32 := by
  unfold RevSb
  have : (fun v => if bid (1 / 8 : ℝ) (1 : Fin 3) ≤ bid (1 / 8) (sB v) then bid (1 / 8 : ℝ) (sB v) else 0)
      = fun v => 1 / 8 + (Ioi (1 / 2 : ℝ)).indicator (fun _ => 1 / 8) v := by
    ext v; unfold sB
    by_cases h : v ≤ 1 / 2
    · rw [if_pos h, Set.indicator_of_notMem (show v ∉ Ioi (1 / 2 : ℝ) from not_lt.mpr h), bid1]
      norm_num
    · rw [if_neg h, Set.indicator_of_mem (show v ∈ Ioi (1 / 2 : ℝ) from not_le.mp h), bid1, bid2]
      norm_num
  rw [this, integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_const _ measurableSet_Ioi, real_Ioi, cdf_exMu ⟨by norm_num, by norm_num⟩]
  norm_num [exF]

lemma totalRev_ex (T : ℕ) :
    totalRev exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) = n2c T * (1 / 8) + n1c T * (5 / 32) := by
  unfold totalRev
  simp only [eseq_exSeqLaw]
  rw [← sum_cond]
  exact Finset.sum_congr rfl (fun t _ => by
    rw [exStrat_eq, exSeq_eq]; split_ifs
    · exact revA
    · exact revB)

lemma rev_bound (T : ℕ) :
    Myer (cdf exMu) * T + T / 64 ≤ totalRev exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) := by
  rw [totalRev_ex, myer_exMu]
  have h1 := n1c_add T
  have h2 : n2c T = T / 2 := n2c_eq T
  have h3 : T ≤ 2 * n1c T := by omega
  have h1' : (n1c T : ℝ) + n2c T = T := by exact_mod_cast h1
  have h3' : (T : ℝ) ≤ 2 * n1c T := by exact_mod_cast h3
  nlinarith

end OLOBidRobust

open OLOBidRobust

theorem solution :
    IsProbabilityMeasure exMu ∧ exMu (Icc 0 1) = 1 ∧ exMu ≪ volume ∧
    (∀ x ∈ Icc (0 : ℝ) 1, cdf exMu x = exF x) ∧
    (∀ T : ℕ, Antitone (fun t : Fin T => bid (1 / 8) (exSeq T t))) ∧
    (∀ (T : ℕ) (t : Fin T), IsMonoLC (1 / 8) (exStrat T t)) ∧
    Myer (cdf exMu) = 1 / 8 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, 2 ≤ T →
      Regret exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) ≤ -c * T ∧
      Myer (cdf exMu) * T + c * T ≤ totalRev exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t)) ∧
    (∀ T : ℕ, 2 ≤ T → Even T →
      Regret exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t) ≤ -(9 / 1000) * T ∧
      Myer (cdf exMu) * T + T / 64 ≤
        totalRev exMu (1 / 8) (exSeqLaw T) (fun t _ => exStrat T t)) := by
  refine ⟨exMu_prob, exMu_Icc, exMu_ac, fun x hx => cdf_exMu hx, ?_, ?_, myer_exMu, ?_, ?_⟩
  · intro T t t' htt'
    simp only [exSeq_eq]
    have h : (t : ℕ) ≤ t' := htt'
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · rw [bid1, bid2]; norm_num
    · exact le_rfl
  · intro T t
    rw [exStrat_eq]
    split_ifs
    · exact step_monoLC (by norm_num) 0 2 (by decide)
    · exact step_monoLC (by norm_num) 1 2 (by decide)
  · refine ⟨1 / 200, by norm_num, fun T hT => ⟨?_, ?_⟩⟩
    · have hD2 := D2_le
      have hD3 := D3_le
      obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' T
      · have := regret_even m
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        push_cast
        nlinarith
      · have hm : 1 ≤ m := by omega
        have := regret_odd m hm
        have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        nlinarith
    · have := rev_bound T
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      nlinarith
  · intro T hT hev
    refine ⟨?_, rev_bound T⟩
    obtain ⟨m, rfl⟩ := hev
    have := regret_even m
    have hD2 := D2_le
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have e : m + m = 2 * m := by ring
    rw [e]
    push_cast
    nlinarith
