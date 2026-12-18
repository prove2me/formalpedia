-- Prove2me | solution 1 for ExplainInfoDesign.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:49:42.255882+00:00
-- url     : https://prove2.me/submissions/b8d0b2a6-8a50-47f7-a2c9-d6f2161b8416

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace T23

open ExplainInfoDesign

/-- bathtub bound (left). -/
theorem bath_left (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1)
    (b b' : ℝ) (hbb : b ≤ b') :
    (∫ θ in Icc b b', g θ) ^ 2 / 2 ≤ ∫ θ in Icc b b', g θ * (θ - b) := by
  set P := ∫ θ in Icc b b', g θ with hP
  have hgi : IntegrableOn g (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hg.aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
  have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_Icc fun θ _ => h0 θ
  have hPl : P ≤ b' - b := by
    have : P ≤ ∫ θ in Icc b b', (1:ℝ) := setIntegral_mono hgi (by simp) h1
    simpa [Real.volume_Icc, hbb] using this
  have hcont : ContinuousOn (fun θ : ℝ => θ - b - P) (Icc b b') := by fun_prop
  have hi2 : IntegrableOn (fun θ : ℝ => θ - b - P) (Icc b b') :=
    hcont.integrableOn_compact isCompact_Icc
  have hgi3 : IntegrableOn (fun θ => g θ * (θ - b - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact (show Measurable (fun θ => g θ * (θ - b - P)) by fun_prop).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  set ind : ℝ → ℝ := Set.indicator (Iio (b + P)) 1 with hind
  have hindi : IntegrableOn (fun θ => ind θ * (θ - b - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact ((measurable_const.indicator measurableSet_Iio).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · simp only [hind, Set.indicator]; split_ifs <;> simp
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  have hpt : ∫ θ in Icc b b', ind θ * (θ - b - P) ≤ ∫ θ in Icc b b', g θ * (θ - b - P) := by
    apply setIntegral_mono_on hindi hgi3 measurableSet_Icc
    intro θ _
    simp only [hind, Set.indicator, mem_Iio, Pi.one_apply]
    split_ifs with h
    · nlinarith [h1 θ]
    · nlinarith [h0 θ]
  have hL : ∫ θ in Icc b b', ind θ * (θ - b - P) = - P ^ 2 / 2 := by
    have : (fun θ => ind θ * (θ - b - P)) = Set.indicator (Iio (b + P)) (fun θ => θ - b - P) := by
      funext θ; simp only [hind, Set.indicator]; split_ifs <;> simp
    rw [this, setIntegral_indicator measurableSet_Iio]
    have hs : Icc b b' ∩ Iio (b + P) = Ico b (b + P) := by
      ext θ; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [hs, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [integral_id]
    ring
  have hsplit : ∫ θ in Icc b b', g θ * (θ - b - P) =
      (∫ θ in Icc b b', g θ * (θ - b)) - P * P := by
    have : (fun θ => g θ * (θ - b - P)) = fun θ => g θ * (θ - b) - P * g θ := by
      funext θ; ring
    have hA : IntegrableOn (fun θ => g θ * (θ - b)) (Icc b b') := by
      refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b|)) ?_ ?_ ?_
      · simp
      · exact (show Measurable (fun θ => g θ * (θ - b)) by fun_prop).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun θ hθ => ?_
        rw [norm_mul]
        apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
        · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
        · rw [Real.norm_eq_abs]
          have := hθ.1; have := hθ.2
          rw [abs_le]; constructor <;>
            [nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b'];
             nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b']]
    rw [this, integral_sub hA (hgi.const_mul P), integral_const_mul, ← hP]
  rw [hsplit, hL] at hpt
  nlinarith

/-- bathtub bound (right). -/
theorem bath_right (g : ℝ → ℝ) (hg : Measurable g) (h0 : ∀ θ, 0 ≤ g θ) (h1 : ∀ θ, g θ ≤ 1)
    (b b' : ℝ) (hbb : b ≤ b') :
    (∫ θ in Icc b b', g θ) ^ 2 / 2 ≤ ∫ θ in Icc b b', g θ * (b' - θ) := by
  set P := ∫ θ in Icc b b', g θ with hP
  have hgi : IntegrableOn g (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hg.aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
  have hP0 : 0 ≤ P := setIntegral_nonneg measurableSet_Icc fun θ _ => h0 θ
  have hPl : P ≤ b' - b := by
    have : P ≤ ∫ θ in Icc b b', (1:ℝ) := setIntegral_mono hgi (by simp) h1
    simpa [Real.volume_Icc, hbb] using this
  have hcont : ContinuousOn (fun θ : ℝ => b' - θ - P) (Icc b b') := by fun_prop
  have hi2 : IntegrableOn (fun θ : ℝ => b' - θ - P) (Icc b b') :=
    hcont.integrableOn_compact isCompact_Icc
  have hgi3 : IntegrableOn (fun θ => g θ * (b' - θ - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact (show Measurable (fun θ => g θ * (b' - θ - P)) by fun_prop).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  set ind : ℝ → ℝ := Set.indicator (Ioi (b' - P)) 1 with hind
  have hindi : IntegrableOn (fun θ => ind θ * (b' - θ - P)) (Icc b b') := by
    refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b| + |P|)) ?_ ?_ ?_
    · simp
    · exact ((measurable_const.indicator measurableSet_Ioi).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [norm_mul]
      apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
      · simp only [hind, Set.indicator]; split_ifs <;> simp
      · rw [Real.norm_eq_abs]
        have := hθ.1; have := hθ.2
        rw [abs_le]; constructor <;>
          [nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b'];
           nlinarith [abs_nonneg b, abs_nonneg b', abs_nonneg P, neg_abs_le b, le_abs_self b',
            neg_abs_le P, le_abs_self P, le_abs_self b, neg_abs_le b']]
  have hpt : ∫ θ in Icc b b', ind θ * (b' - θ - P) ≤ ∫ θ in Icc b b', g θ * (b' - θ - P) := by
    apply setIntegral_mono_on hindi hgi3 measurableSet_Icc
    intro θ _
    simp only [hind, Set.indicator, mem_Ioi, Pi.one_apply]
    split_ifs with h
    · nlinarith [h1 θ]
    · nlinarith [h0 θ]
  have hL : ∫ θ in Icc b b', ind θ * (b' - θ - P) = - P ^ 2 / 2 := by
    have : (fun θ => ind θ * (b' - θ - P)) = Set.indicator (Ioi (b' - P)) (fun θ => b' - θ - P) := by
      funext θ; simp only [hind, Set.indicator]; split_ifs <;> simp
    rw [this, setIntegral_indicator measurableSet_Ioi]
    have hs : Icc b b' ∩ Ioi (b' - P) = Ioc (b' - P) b' := by
      ext θ; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨by linarith, h3⟩, h1⟩
    rw [hs, ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [integral_id]
    ring
  have hsplit : ∫ θ in Icc b b', g θ * (b' - θ - P) =
      (∫ θ in Icc b b', g θ * (b' - θ)) - P * P := by
    have : (fun θ => g θ * (b' - θ - P)) = fun θ => g θ * (b' - θ) - P * g θ := by
      funext θ; ring
    have hA : IntegrableOn (fun θ => g θ * (b' - θ)) (Icc b b') := by
      refine Measure.integrableOn_of_bounded (M := 1 * (|b| + |b'| + |b|)) ?_ ?_ ?_
      · simp
      · exact (show Measurable (fun θ => g θ * (b' - θ)) by fun_prop).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun θ hθ => ?_
        rw [norm_mul]
        apply mul_le_mul _ _ (norm_nonneg _) (by norm_num)
        · rw [Real.norm_eq_abs, abs_of_nonneg (h0 θ)]; exact h1 θ
        · rw [Real.norm_eq_abs]
          have := hθ.1; have := hθ.2
          rw [abs_le]; constructor <;>
            [nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b'];
             nlinarith [abs_nonneg b, abs_nonneg b', neg_abs_le b, le_abs_self b',
              le_abs_self b, neg_abs_le b']]
    rw [this, integral_sub hA (hgi.const_mul P), integral_const_mul, ← hP]
  rw [hsplit, hL] at hpt
  nlinarith


/-- core arithmetic, case u2 ≤ u1. -/
theorem coreA (a c p1 p2 u1 u2 : ℝ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hs : p1 + p2 = 1)
    (hm : p1 * a + p2 * c = 1 / 2) (hac : a ≤ c) (h1 : p1 ≤ 2 * a) (h2 : p2 ≤ 2 * (1 - c))
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (h12 : u2 ≤ u1) :
    2 / 3 * (p1 * u1 + p2 * u2) ≤
      max (2 * a * u1 + max (2 * c - 4 * a) 0 * u2) (2 * (1 - c) * u2 + max (4 * c - 2 * a - 2) 0 * u1) := by
  have hp2' : p2 = 1 - p1 := by linarith
  subst hp2'
  have hA0 : 2 * a * u1 ≤ 2 * a * u1 + max (2 * c - 4 * a) 0 * u2 := by
    nlinarith [le_max_right (2 * c - 4 * a) 0]
  have hB0 : 2 * (1 - c) * u2 ≤ 2 * (1 - c) * u2 + max (4 * c - 2 * a - 2) 0 * u1 := by
    nlinarith [le_max_right (4 * c - 2 * a - 2) 0]
  rcases le_or_gt (c - a) (1 / 3) with hd | hd
  · by_cases hA : 2 / 3 * (p1 * u1 + (1 - p1) * u2) ≤ 2 * a * u1
    · exact le_trans hA (le_trans hA0 (le_max_left _ _))
    · push Not at hA
      refine le_trans ?_ (le_trans hB0 (le_max_right _ _))
      have ea : 2 * a = 1 - 2 * (1 - p1) * (c - a) := by linarith
      have ec : 2 * (1 - c) = 1 - 2 * p1 * (c - a) := by linarith
      have q1 : (1 - p1) * (c - a) ≤ (1 - p1) * (1 / 3) := mul_le_mul_of_nonneg_left hd hp2.le
      have q2 : p1 * (c - a) ≤ p1 * (1 / 3) := mul_le_mul_of_nonneg_left hd hp1.le
      have ha : 1 + 2 * p1 ≤ 3 * (2 * a) := by linarith
      have hc : 3 - 2 * p1 ≤ 3 * (2 * (1 - c)) := by linarith
      have ha' := mul_le_mul_of_nonneg_right ha hu1
      have hc' := mul_le_mul_of_nonneg_right hc hu2
      have hu : u1 < 2 * (1 - p1) * u2 := by nlinarith
      have h4 : 4 * p1 * (1 - p1) ≤ 1 := by nlinarith [sq_nonneg (2 * p1 - 1)]
      have : 2 * p1 * u1 ≤ u2 := by nlinarith
      nlinarith
  · have hX : 2 * c - 4 * a ≤ max (2 * c - 4 * a) 0 := le_max_left _ _
    refine le_trans ?_ (le_max_left _ _)
    have e1 : 0 ≤ (u1 - u2) * (2 * a - 2 / 3 * p1) := mul_nonneg (by linarith) (by linarith)
    have e2 : 0 ≤ u2 * (2 * c - 2 * a - 2 / 3) := mul_nonneg hu2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hX hu2]

theorem core (a c p1 p2 u1 u2 : ℝ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hs : p1 + p2 = 1)
    (hm : p1 * a + p2 * c = 1 / 2) (hac : a ≤ c) (h1 : p1 ≤ 2 * a) (h2 : p2 ≤ 2 * (1 - c))
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    2 / 3 * (p1 * u1 + p2 * u2) ≤
      max (2 * a * u1 + max (2 * c - 4 * a) 0 * u2) (2 * (1 - c) * u2 + max (4 * c - 2 * a - 2) 0 * u1) := by
  rcases le_total u2 u1 with h12 | h12
  · exact coreA a c p1 p2 u1 u2 hp1 hp2 hs hm hac h1 h2 hu1 hu2 h12
  · have := coreA (1 - c) (1 - a) p2 p1 u2 u1 hp2 hp1 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hu2 hu1 h12
    have e1 : 2 * (1 - (1 - a)) = 2 * a := by ring
    have e2 : 2 * (1 - a) - 4 * (1 - c) = 4 * c - 2 * a - 2 := by ring
    have e3 : 4 * (1 - a) - 2 * (1 - c) - 2 = 2 * c - 4 * a := by ring
    rw [e1, e2, e3, max_comm] at this
    linarith

theorem integral_nu (b b' : ℝ) (h : b < b') (f : ℝ → ℝ) :
    ∫ θ, f θ ∂((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) =
      (b' - b)⁻¹ * ∫ θ in Icc b b', f θ := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

theorem sig_le_one {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (θ : ℝ) : π.sig s θ ≤ 1 := by
  rw [← π.sum_sig θ]; exact Finset.single_le_sum (fun i _ => π.sig_nonneg i θ) (Finset.mem_univ s)

theorem ind_int (b b' l r : ℝ) (hbl : b ≤ l) (hlr : l ≤ r) (hrb : r ≤ b') (T : Set ℝ)
    (hTm : MeasurableSet T) (hT1 : Ioo l r ⊆ T) (hT2 : Icc b b' ∩ T ⊆ Icc l r) (h : ℝ → ℝ) :
    ∫ θ in Icc b b', T.indicator 1 θ * h θ = ∫ θ in l..r, h θ := by
  have e : (fun θ => T.indicator 1 θ * h θ) = T.indicator h := by
    funext θ; simp only [Set.indicator]; split_ifs <;> simp
  rw [e, setIntegral_indicator hTm]
  have hae : (Icc b b' ∩ T : Set ℝ) =ᵐ[volume] Icc l r := by
    apply ae_eq_of_subset_of_measure_ge hT2
    · rw [Real.volume_Icc]
      calc ENNReal.ofReal (r - l) = volume (Ioo l r) := (Real.volume_Ioo).symm
        _ ≤ volume (Icc b b' ∩ T) := measure_mono (fun θ hθ =>
            ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hT1 hθ⟩)
    · exact (measurableSet_Icc.inter hTm).nullMeasurableSet
    · simp [Real.volume_Icc]
  rw [setIntegral_congr_set hae, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hlr]

/-- the three-interval scheme -/
noncomputable def three (x1 x2 : ℝ) (hx : x1 ≤ x2) : Scheme ℝ 3 where
  sig := fun i => (![Iio x1, Ico x1 x2, Ici x2] i).indicator 1
  measurable_sig := by
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact measurable_const.indicator (by measurability)
  sig_nonneg := by
    intro i θ; simp only [Set.indicator]; split_ifs <;> simp
  sum_sig := by
    intro θ
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Set.indicator, mem_Iio, mem_Ico,
      mem_Ici, Pi.one_apply]
    by_cases h1 : θ < x1
    · have : ¬ x1 ≤ θ := by linarith
      have : ¬ x2 ≤ θ := by linarith
      simp [*]
    · by_cases h2 : θ < x2
      · have : x1 ≤ θ := by linarith
        have : ¬ x2 ≤ θ := by linarith
        simp [*]
      · have : x1 ≤ θ := by linarith
        have : x2 ≤ θ := by linarith
        simp [*]

theorem term_eq (b b' l r : ℝ) (hb : b < b') (hbl : b ≤ l) (hlr : l ≤ r) (hrb : r ≤ b') (T : Set ℝ)
    (hTm : MeasurableSet T) (hT1 : Ioo l r ⊆ T) (hT2 : Icc b b' ∩ T ⊆ Icc l r) (u : ℝ → ℝ) :
    (∫ θ, T.indicator (1 : ℝ → ℝ) θ ∂((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b'))) *
      u ((∫ θ, T.indicator (1 : ℝ → ℝ) θ ∂((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')))⁻¹ •
        ∫ θ, T.indicator (1 : ℝ → ℝ) θ • θ ∂((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b'))) =
      (b' - b)⁻¹ * ((r - l) * u ((l + r) / 2)) := by
  have h0 := ind_int b b' l r hbl hlr hrb T hTm hT1 hT2 (fun _ => 1)
  have h1 := ind_int b b' l r hbl hlr hrb T hTm hT1 hT2 (fun θ => θ)
  simp only [mul_one] at h0
  rw [integral_nu b b' hb, integral_nu b b' hb]
  simp only [smul_eq_mul]
  rw [h0, h1, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, mul_one]
  rcases eq_or_lt_of_le hlr with h | h
  · subst h; simp
  · have hb' : 0 < b' - b := by linarith
    have hrl : r - l ≠ 0 := by linarith
    have harg : ((b' - b)⁻¹ * (r - l))⁻¹ * ((b' - b)⁻¹ * ((r ^ 2 - l ^ 2) / 2)) = (l + r) / 2 := by
      field_simp; ring
    rw [harg]; ring

theorem three_value (b b' x1 x2 : ℝ) (hb : b < b') (h1 : b ≤ x1) (h12 : x1 ≤ x2) (h2 : x2 ≤ b')
    (u : ℝ → ℝ) :
    IsIntervalPartitionalOn b b' 3 (three x1 x2 h12) ∧
    expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u (three x1 x2 h12) =
      (b' - b)⁻¹ * ((x1 - b) * u ((b + x1) / 2) + (x2 - x1) * u ((x1 + x2) / 2) +
        (b' - x2) * u ((x2 + b') / 2)) := by
  constructor
  · refine ⟨fun n => if n = 0 then b else if n = 1 then x1 else if n = 2 then x2 else b', by simp,
      by simp, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp <;> linarith
    · intro i θ hθ
      fin_cases i <;> simp [three, Set.indicator] at hθ ⊢
      · exact hθ.2
      · exact ⟨hθ.1.le, hθ.2⟩
      · exact hθ.1.le
  · simp only [expUtil, sigProb, postMean, Fin.sum_univ_three]
    have e0 := term_eq b b' b x1 hb le_rfl h1 (by linarith) (Iio x1) measurableSet_Iio
      (fun θ hθ => hθ.2) (fun θ hθ => ⟨hθ.1.1, le_of_lt hθ.2⟩) u
    have e1 := term_eq b b' x1 x2 hb h1 h12 h2 (Ico x1 x2) measurableSet_Ico
      (fun θ hθ => ⟨hθ.1.le, hθ.2⟩) (fun θ hθ => ⟨hθ.2.1, hθ.2.2.le⟩) u
    have e2 := term_eq b b' x2 b' hb (by linarith) h2 le_rfl (Ici x2) measurableSet_Ici
      (fun θ hθ => hθ.1.le) (fun θ hθ => ⟨hθ.2, hθ.1.2⟩) u
    simp only [three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [e0, e1, e2]; ring

theorem coreAbs (b b' P1 P2 μ1 μ2 u1 u2 : ℝ) (hb : b < b') (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hs : P1 + P2 = b' - b) (hm : P1 * μ1 + P2 * μ2 = (b' ^ 2 - b ^ 2) / 2) (hle : μ1 ≤ μ2)
    (h1 : P1 ≤ 2 * (μ1 - b)) (h2 : P2 ≤ 2 * (b' - μ2)) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    2 / 3 * (P1 * u1 + P2 * u2) ≤
      max (2 * (μ1 - b) * u1 + max (2 * μ2 - 4 * μ1 + 2 * b) 0 * u2)
        (2 * (b' - μ2) * u2 + max (4 * μ2 - 2 * μ1 - 2 * b') 0 * u1) := by
  set ℓ := b' - b with hℓdef
  have hℓ : 0 < ℓ := by linarith
  have H := core ((μ1 - b) / ℓ) ((μ2 - b) / ℓ) (P1 / ℓ) (P2 / ℓ) u1 u2 (by positivity) (by positivity)
    (by rw [← add_div, hs, div_self hℓ.ne'])
    (by rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_iff (by positivity)]; nlinarith)
    (by apply div_le_div_of_nonneg_right _ hℓ.le; linarith)
    (by rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ hℓ.le; linarith)
    (by rw [show (1:ℝ) - (μ2 - b) / ℓ = (b' - μ2) / ℓ by field_simp; ring, mul_div_assoc'];
        apply div_le_div_of_nonneg_right _ hℓ.le; linarith) hu1 hu2
  have m1 : ℓ * max (2 * ((μ2 - b) / ℓ) - 4 * ((μ1 - b) / ℓ)) 0 = max (2 * μ2 - 4 * μ1 + 2 * b) 0 := by
    rw [mul_max_of_nonneg _ _ hℓ.le, mul_zero]; congr 1; field_simp; ring
  have m2 : ℓ * max (4 * ((μ2 - b) / ℓ) - 2 * ((μ1 - b) / ℓ) - 2) 0 =
      max (4 * μ2 - 2 * μ1 - 2 * b') 0 := by
    rw [mul_max_of_nonneg _ _ hℓ.le, mul_zero]; congr 1; field_simp; ring
  have := mul_le_mul_of_nonneg_left H hℓ.le
  rw [mul_max_of_nonneg _ _ hℓ.le] at this
  have eL : ℓ * (2 / 3 * (P1 / ℓ * u1 + P2 / ℓ * u2)) = 2 / 3 * (P1 * u1 + P2 * u2) := by
    field_simp
  have eA : ℓ * (2 * ((μ1 - b) / ℓ) * u1 + max (2 * ((μ2 - b) / ℓ) - 4 * ((μ1 - b) / ℓ)) 0 * u2) =
      2 * (μ1 - b) * u1 + max (2 * μ2 - 4 * μ1 + 2 * b) 0 * u2 := by
    rw [← m1]; field_simp
  have eB : ℓ * (2 * (1 - (μ2 - b) / ℓ) * u2 + max (4 * ((μ2 - b) / ℓ) - 2 * ((μ1 - b) / ℓ) - 2) 0 * u1) =
      2 * (b' - μ2) * u2 + max (4 * μ2 - 2 * μ1 - 2 * b') 0 * u1 := by
    rw [← m2]; field_simp; ring
  rw [eL, eA, eB] at this
  exact this

theorem pick (u : ℝ → ℝ) (hu0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ u x) (b b' P1 P2 μ1 μ2 : ℝ) (hb : 0 ≤ b)
    (hbb : b < b') (hb' : b' ≤ 1) (hP1 : 0 < P1) (hP2 : 0 < P2) (hs : P1 + P2 = b' - b)
    (hm : P1 * μ1 + P2 * μ2 = (b' ^ 2 - b ^ 2) / 2) (hle : μ1 ≤ μ2) (h1 : P1 ≤ 2 * (μ1 - b))
    (h2 : P2 ≤ 2 * (b' - μ2)) :
    ∃ x1 x2 : ℝ, ∃ h12 : x1 ≤ x2, b ≤ x1 ∧ x2 ≤ b' ∧
      2 / 3 * (P1 * u μ1 + P2 * u μ2) ≤ (x1 - b) * u ((b + x1) / 2) + (x2 - x1) * u ((x1 + x2) / 2) +
        (b' - x2) * u ((x2 + b') / 2) := by
  have hmid1 : μ1 ≤ (b + b') / 2 := by
    have : (P1 + P2) * μ1 ≤ (P1 + P2) * ((b + b') / 2) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hmid2 : (b + b') / 2 ≤ μ2 := by
    have : (P1 + P2) * ((b + b') / 2) ≤ (P1 + P2) * μ2 := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hd : μ2 - μ1 ≤ (b' - b) / 2 := by linarith
  have hμ1 : b ≤ μ1 := by linarith
  have hμ2 : μ2 ≤ b' := by linarith
  have u1 := hu0 μ1 ⟨by linarith, by linarith⟩
  have u2 := hu0 μ2 ⟨by linarith, by linarith⟩
  have key := coreAbs b b' P1 P2 μ1 μ2 (u μ1) (u μ2) hbb hP1 hP2 hs hm hle h1 h2 u1 u2
  have hnn : ∀ x y : ℝ, b ≤ x → x ≤ y → y ≤ b' → 0 ≤ (y - x) * u ((x + y) / 2) :=
    fun x y hx hxy hy => mul_nonneg (by linarith) (hu0 _ ⟨by linarith, by linarith⟩)
  rcases le_total (2 * (μ1 - b) * u μ1 + max (2 * μ2 - 4 * μ1 + 2 * b) 0 * u μ2)
      (2 * (b' - μ2) * u μ2 + max (4 * μ2 - 2 * μ1 - 2 * b') 0 * u μ1) with hAB | hAB
  · rw [max_eq_right hAB] at key
    set m := max (4 * μ2 - 2 * μ1 - 2 * b') 0 with hmdef
    have hm0 : 0 ≤ m := le_max_right _ _
    have hmb : m ≤ 2 * μ2 - b' - b := max_le (by linarith) (by linarith)
    refine ⟨2 * μ2 - b' - m, 2 * μ2 - b', by linarith, by linarith, by linarith, ?_⟩
    have hlast : (b' - (2 * μ2 - b')) * u ((2 * μ2 - b' + b') / 2) = 2 * (b' - μ2) * u μ2 := by
      rw [show (2 * μ2 - b' + b') / 2 = μ2 by ring]; ring
    have hmidt : (2 * μ2 - b' - (2 * μ2 - b' - m)) * u ((2 * μ2 - b' - m + (2 * μ2 - b')) / 2) =
        m * u μ1 := by
      rw [show 2 * μ2 - b' - (2 * μ2 - b' - m) = m by ring]
      rcases le_total (4 * μ2 - 2 * μ1 - 2 * b') 0 with h | h
      · rw [hmdef, max_eq_right h]; simp
      · rw [hmdef, max_eq_left h]; congr 2; ring
    have hfirst := hnn b (2 * μ2 - b' - m) le_rfl (by linarith) (by linarith)
    rw [hlast, hmidt]; linarith
  · rw [max_eq_left hAB] at key
    set m := max (2 * μ2 - 4 * μ1 + 2 * b) 0 with hmdef
    have hm0 : 0 ≤ m := le_max_right _ _
    have hmb : m ≤ b' + b - 2 * μ1 := max_le (by linarith) (by linarith)
    refine ⟨2 * μ1 - b, 2 * μ1 - b + m, by linarith, by linarith, by linarith, ?_⟩
    have hfirst : (2 * μ1 - b - b) * u ((b + (2 * μ1 - b)) / 2) = 2 * (μ1 - b) * u μ1 := by
      rw [show (b + (2 * μ1 - b)) / 2 = μ1 by ring]; ring
    have hmidt : (2 * μ1 - b + m - (2 * μ1 - b)) * u ((2 * μ1 - b + (2 * μ1 - b + m)) / 2) =
        m * u μ2 := by
      rw [show 2 * μ1 - b + m - (2 * μ1 - b) = m by ring]
      rcases le_total (2 * μ2 - 4 * μ1 + 2 * b) 0 with h | h
      · rw [hmdef, max_eq_right h]; simp
      · rw [hmdef, max_eq_left h]; congr 2; ring
    have hlast := hnn (2 * μ1 - b + m) b' (by linarith) (by linarith) le_rfl
    rw [hfirst, hmidt]; linarith

theorem main (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (b b' : ℝ) (hb : 0 ≤ b)
    (hbb : b < b') (hb' : b' ≤ 1) (π : Scheme ℝ 2) :
    ∃ π₃ : Scheme ℝ 3, IsIntervalPartitionalOn b b' 3 π₃ ∧
      (2 / 3 : ℝ) * expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π ≤
        expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π₃ := by
  have hu0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ u x := fun x hx => (hu.mem_Icc x hx).1
  have hℓ : 0 < b' - b := by linarith
  have hint : ∀ s, IntegrableOn (π.sig s) (Icc b b') := fun s => by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ (π.measurable_sig s).aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]; exact sig_le_one π s θ
  have hintQ : ∀ s, IntegrableOn (fun θ => π.sig s θ * θ) (Icc b b') := fun s =>
    (hint s).mul_continuousOn continuous_id.continuousOn isCompact_Icc
  set P : Fin 2 → ℝ := fun s => ∫ θ in Icc b b', π.sig s θ with hP
  set Q : Fin 2 → ℝ := fun s => ∫ θ in Icc b b', π.sig s θ * θ with hQ
  have hPsum : P 0 + P 1 = b' - b := by
    simp only [hP]
    rw [← integral_add (hint 0) (hint 1)]
    have : ∀ θ, π.sig 0 θ + π.sig 1 θ = 1 := fun θ => by simpa [Fin.sum_univ_two] using π.sum_sig θ
    simp only [this]
    simp [Real.volume_Icc, hbb.le]
  have hQsum : Q 0 + Q 1 = (b' ^ 2 - b ^ 2) / 2 := by
    simp only [hQ]
    rw [← integral_add (hintQ 0) (hintQ 1)]
    have : ∀ θ, π.sig 0 θ * θ + π.sig 1 θ * θ = θ := fun θ => by
      have := π.sum_sig θ; simp only [Fin.sum_univ_two] at this; rw [← add_mul, this, one_mul]
    simp only [this]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hbb.le, integral_id]
  have hPnn : ∀ s, 0 ≤ P s := fun s => setIntegral_nonneg measurableSet_Icc fun θ _ => π.sig_nonneg s θ
  have bL : ∀ s, P s ^ 2 / 2 ≤ Q s - b * P s := fun s => by
    have := bath_left (π.sig s) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) b b' hbb.le
    have e : ∫ θ in Icc b b', π.sig s θ * (θ - b) = Q s - b * P s := by
      simp only [mul_sub, hP, hQ]
      rw [integral_sub (hintQ s) ((hint s).mul_const b), integral_mul_const]; ring
    rw [e] at this; exact this
  have bR : ∀ s, P s ^ 2 / 2 ≤ b' * P s - Q s := fun s => by
    have := bath_right (π.sig s) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) b b' hbb.le
    have e : ∫ θ in Icc b b', π.sig s θ * (b' - θ) = b' * P s - Q s := by
      simp only [mul_sub, hP, hQ]
      rw [integral_sub ((hint s).mul_const b') (hintQ s), integral_mul_const]; ring
    rw [e] at this; exact this
  have hkey : ∀ x y : ℝ, ((b' - b)⁻¹ * x)⁻¹ * ((b' - b)⁻¹ * y) = y / x := fun x y => by
    calc ((b' - b)⁻¹ * x)⁻¹ * ((b' - b)⁻¹ * y) = ((b' - b) * (b' - b)⁻¹) * (y * x⁻¹) := by
          rw [mul_inv, inv_inv]; ring
      _ = y / x := by rw [mul_inv_cancel₀ hℓ.ne', one_mul, div_eq_mul_inv]
  have hexp : expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π =
      (b' - b)⁻¹ * (P 0 * u (Q 0 / P 0) + P 1 * u (Q 1 / P 1)) := by
    simp only [expUtil, sigProb, postMean, Fin.sum_univ_two, smul_eq_mul, integral_nu b b' hbb]
    rw [hkey, hkey]; simp only [hP, hQ]; ring
  have hfin : ∀ x1 x2 : ℝ, ∀ h12 : x1 ≤ x2, b ≤ x1 → x2 ≤ b' →
      2 / 3 * (P 0 * u (Q 0 / P 0) + P 1 * u (Q 1 / P 1)) ≤ (x1 - b) * u ((b + x1) / 2) +
        (x2 - x1) * u ((x1 + x2) / 2) + (b' - x2) * u ((x2 + b') / 2) →
      ∃ π₃ : Scheme ℝ 3, IsIntervalPartitionalOn b b' 3 π₃ ∧
      (2 / 3 : ℝ) * expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π ≤
        expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π₃ := by
    intro x1 x2 h12 h1 h2 hV
    obtain ⟨hpart, hval⟩ := three_value b b' x1 x2 hbb h1 h12 h2 u
    refine ⟨three x1 x2 h12, hpart, ?_⟩
    rw [hval, hexp]
    have := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hℓ.le)
    calc 2 / 3 * ((b' - b)⁻¹ * (P 0 * u (Q 0 / P 0) + P 1 * u (Q 1 / P 1)))
        = (b' - b)⁻¹ * (2 / 3 * (P 0 * u (Q 0 / P 0) + P 1 * u (Q 1 / P 1))) := by ring
      _ ≤ _ := this
  have hmidu : 0 ≤ u ((b + b') / 2) := hu0 _ ⟨by linarith, by linarith⟩
  by_cases hz0 : P 0 = 0
  · have hQ0 : Q 0 = 0 := by have := bL 0; have := bR 0; rw [hz0] at *; nlinarith
    have hP1 : P 1 = b' - b := by linarith
    have hQ1 : Q 1 / P 1 = (b + b') / 2 := by
      rw [hP1, show Q 1 = (b' ^ 2 - b ^ 2) / 2 by linarith]; field_simp; ring
    refine hfin b b' hbb.le le_rfl le_rfl ?_
    rw [hz0, hQ1, hP1]; simp only [sub_self, zero_mul, add_zero, zero_add]
    nlinarith [mul_nonneg hℓ.le hmidu]
  by_cases hz1 : P 1 = 0
  · have hQ1' : Q 1 = 0 := by have := bL 1; have := bR 1; rw [hz1] at *; nlinarith
    have hP0 : P 0 = b' - b := by linarith
    have hQ0 : Q 0 / P 0 = (b + b') / 2 := by
      rw [hP0, show Q 0 = (b' ^ 2 - b ^ 2) / 2 by linarith]; field_simp; ring
    refine hfin b b' hbb.le le_rfl le_rfl ?_
    rw [hz1, hQ0, hP0]; simp only [sub_self, zero_mul, add_zero, zero_add]
    nlinarith [mul_nonneg hℓ.le hmidu]
  have hp0 : 0 < P 0 := lt_of_le_of_ne (hPnn 0) (Ne.symm hz0)
  have hp1 : 0 < P 1 := lt_of_le_of_ne (hPnn 1) (Ne.symm hz1)
  have hQe : ∀ s, P s ≠ 0 → Q s = P s * (Q s / P s) := fun s h => by field_simp
  have hlo : ∀ s, P s ≠ 0 → P s ≤ 2 * (Q s / P s - b) := fun s h => by
    have hq := hQe s h
    have hpos : 0 < P s := lt_of_le_of_ne (hPnn s) (Ne.symm h)
    have : P s * P s ≤ P s * (2 * (Q s / P s - b)) := by have := bL s; nlinarith
    exact le_of_mul_le_mul_left this hpos
  have hhi : ∀ s, P s ≠ 0 → P s ≤ 2 * (b' - Q s / P s) := fun s h => by
    have hq := hQe s h
    have hpos : 0 < P s := lt_of_le_of_ne (hPnn s) (Ne.symm h)
    have : P s * P s ≤ P s * (2 * (b' - Q s / P s)) := by have := bR s; nlinarith
    exact le_of_mul_le_mul_left this hpos
  have hm : P 0 * (Q 0 / P 0) + P 1 * (Q 1 / P 1) = (b' ^ 2 - b ^ 2) / 2 := by
    rw [← hQe 0 hz0, ← hQe 1 hz1]; exact hQsum
  rcases le_total (Q 0 / P 0) (Q 1 / P 1) with h | h
  · obtain ⟨x1, x2, h12, h1, h2, hV⟩ := pick u hu0 b b' (P 0) (P 1) (Q 0 / P 0) (Q 1 / P 1) hb hbb hb'
      hp0 hp1 hPsum hm h (hlo 0 hz0) (hhi 1 hz1)
    exact hfin x1 x2 h12 h1 h2 hV
  · obtain ⟨x1, x2, h12, h1, h2, hV⟩ := pick u hu0 b b' (P 1) (P 0) (Q 1 / P 1) (Q 0 / P 0) hb hbb hb'
      hp1 hp0 (by linarith) (by linarith) h (hlo 1 hz1) (hhi 0 hz0)
    exact hfin x1 x2 h12 h1 h2 (by linarith)

end T23

open ExplainInfoDesign in
theorem solution (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (b b' : ℝ) (hb : 0 ≤ b)
    (hbb' : b < b') (hb' : b' ≤ 1) (π : Scheme ℝ 2) :
    ∃ π₃ : Scheme ℝ 3, IsIntervalPartitionalOn b b' 3 π₃ ∧
      (2 / 3 : ℝ) * expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π ≤
        expUtil ((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) u π₃ :=
  T23.main u hu b b' hb hbb' hb' π
