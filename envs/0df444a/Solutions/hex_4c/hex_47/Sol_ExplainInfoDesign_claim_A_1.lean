-- Prove2me | solution 1 for ExplainInfoDesign.claim_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:53:03.661196+00:00
-- url     : https://prove2.me/submissions/aaf65ff3-31d3-45d1-8d5d-e008080e1620

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment
open MeasureTheory Set

namespace T23A1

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
theorem sig_le_one {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (θ : ℝ) : π.sig s θ ≤ 1 := by
  rw [← π.sum_sig θ]; exact Finset.single_le_sum (fun i _ => π.sig_nonneg i θ) (Finset.mem_univ s)


theorem main {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (hp : 0 < sigProb unifUnit π s) :
    sigProb unifUnit π s / 2 ≤ postMean unifUnit π s ∧
      postMean unifUnit π s ≤ 1 - sigProb unifUnit π s / 2 := by
  have hL := bath_left (π.sig s) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) 0 1 zero_le_one
  have hR := bath_right (π.sig s) (π.measurable_sig s) (π.sig_nonneg s) (sig_le_one π s) 0 1 zero_le_one
  have hint : IntegrableOn (π.sig s) (Icc (0:ℝ) 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) ?_ (π.measurable_sig s).aestronglyMeasurable ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]; exact sig_le_one π s θ
  have hintQ : IntegrableOn (fun θ => π.sig s θ * θ) (Icc (0:ℝ) 1) :=
    hint.mul_continuousOn continuous_id.continuousOn isCompact_Icc
  set P := ∫ θ in Icc (0:ℝ) 1, π.sig s θ with hP
  set Q := ∫ θ in Icc (0:ℝ) 1, π.sig s θ * θ with hQ
  have e1 : ∫ θ in Icc (0:ℝ) 1, π.sig s θ * (θ - 0) = Q := by simp only [sub_zero, hQ]
  have e2 : ∫ θ in Icc (0:ℝ) 1, π.sig s θ * (1 - θ) = P - Q := by
    simp only [mul_sub, mul_one]; rw [integral_sub hint hintQ]
  rw [e1] at hL; rw [e2] at hR
  have hsp : sigProb unifUnit π s = P := rfl
  have hpm : postMean unifUnit π s = Q / P := by
    simp only [postMean, hsp, smul_eq_mul]; rw [div_eq_inv_mul]; rfl
  rw [hsp] at hp ⊢; rw [hpm]
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

end T23A1

open ExplainInfoDesign in
theorem solution {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (hp : 0 < sigProb unifUnit π s) :
    sigProb unifUnit π s / 2 ≤ postMean unifUnit π s ∧
      postMean unifUnit π s ≤ 1 - sigProb unifUnit π s / 2 :=
  T23A1.main π s hp
