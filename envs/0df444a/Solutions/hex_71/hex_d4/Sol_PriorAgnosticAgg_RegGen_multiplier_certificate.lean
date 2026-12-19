-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_multiplier_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:14:57.126803+00:00
-- url     : https://prove2.me/submissions/57c2471b-f68f-4ba1-9c38-be49507ac6b9

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u
namespace PriorAgnosticAgg
open MeasureTheory

namespace MultCert
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold Instance.theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold Instance.theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound (measurable_theta I).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := theta_mem I p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (theta_mem I p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono (integrable_theta I) (integrable_const _)
      (Filter.Eventually.of_forall fun p => (theta_mem I p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

lemma int_of_bdd {g : Bool × I.S₁ × I.S₂ → ℝ} (hg : AEStronglyMeasurable g I.law) (C : ℝ)
    (h : ∀ᵐ p ∂I.law, |g p| ≤ C) : Integrable g I.law :=
  Integrable.of_bound hg C (by filter_upwards [h] with p hp; rwa [Real.norm_eq_abs])

/-- **Following one expert costs at most `1/4`.** For any sub-σ-algebra `m ≤ σ(s₁,s₂)`, with
`r = E[θ | m]` and `B = E[θ | s₁,s₂]`, `E[(r − B)²] ≤ 1/4`. -/
lemma gen_zero (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂)
    (g : Bool × I.S₁ × I.S₂ → ℝ) (hg : StronglyMeasurable[m] g) (C : ℝ)
    (hgb : ∀ᵐ p ∂I.law, |g p| ≤ C) :
    ∫ p, g p * (condExp m I.law I.theta p - I.bayes p) ∂I.law = 0 := by
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans (sigma₁₂_le I)
  set r := condExp m I.law I.theta with hr_def
  set B := I.bayes with hB_def
  have hrm : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have hBm : StronglyMeasurable[I.sigma₁₂] B := stronglyMeasurable_condExp
  have hra : AEStronglyMeasurable r I.law := (hrm.mono hm0).aestronglyMeasurable
  have hBa : AEStronglyMeasurable B I.law := (hBm.mono (sigma₁₂_le I)).aestronglyMeasurable
  have hga : AEStronglyMeasurable g I.law := (hg.mono hm0).aestronglyMeasurable
  have hr01 := condExp_theta_mem I m hm0
  have hB01 : ∀ᵐ p ∂I.law, B p ∈ Set.Icc (0:ℝ) 1 := condExp_theta_mem I I.sigma₁₂ (sigma₁₂_le I)
  have iB : Integrable B I.law := integrable_condExp
  have ir : Integrable r I.law := integrable_condExp
  have tower : condExp m I.law B =ᵐ[I.law] r :=
    condExp_condExp_of_le (μ := I.law) (f := I.theta) hm (sigma₁₂_le I)
  have hsub : condExp m I.law (fun p => r p - B p) =ᵐ[I.law] 0 := by
    have e := condExp_sub (m := m) (μ := I.law) ir iB
    have er : condExp m I.law r = r := condExp_of_stronglyMeasurable hm0 hrm ir
    filter_upwards [e, tower] with p h1 h2
    have : (fun p => r p - B p) = r - B := rfl
    rw [this, h1]; simp [er, h2]
  have ig : Integrable (fun p => g p * (r p - B p)) I.law :=
    int_of_bdd I (hga.mul (hra.sub hBa)) (2 * C)
      (by filter_upwards [hr01, hB01, hgb] with p h1 h2 h3
          rw [abs_mul]
          have a2 : |r p - B p| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          nlinarith [abs_nonneg (g p), abs_nonneg (r p - B p)])
  have isub : Integrable (fun p => r p - B p) I.law := ir.sub iB
  rw [← integral_condExp hm0, show (fun p => g p * (r p - B p)) = g * (fun p => r p - B p) from rfl]
  have := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := I.law) hg ig isub
  have h0 : g * I.law[fun p => r p - B p | m] =ᵐ[I.law] (fun _ => (0:ℝ)) := by
    filter_upwards [hsub] with p hp
    simp only [Pi.mul_apply, hp, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae (this.trans h0)]
  simp

lemma regret_le (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (C : ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (hφ : Measurable φ)
    (hφb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C)
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ 1 / 4 - φ x₁ * x₁ - φ x₂ * x₂ ∧
      (1 - f x₁ x₂) ^ 2 ≤ 1 / 4 + φ x₁ * (1 - x₁) + φ x₂ * (1 - x₂)) :
    regret f I ≤ 1 / 4 := by
  rw [lemma_2_1 _ hf hfm I]
  have h1le := (sigma₁_le_sigma₁₂ I).trans (sigma₁₂_le I)
  have h2le := (sigma₂_le_sigma₁₂ I).trans (sigma₁₂_le I)
  have hr1 := condExp_theta_mem I I.sigma₁ h1le
  have hr2 := condExp_theta_mem I I.sigma₂ h2le
  have hB01 := condExp_theta_mem I I.sigma₁₂ (sigma₁₂_le I)
  have s1 : StronglyMeasurable[I.sigma₁] (fun p => φ (I.report₁ p)) :=
    (hφ.comp (stronglyMeasurable_condExp (m := I.sigma₁)).measurable).stronglyMeasurable
  have s2 : StronglyMeasurable[I.sigma₂] (fun p => φ (I.report₂ p)) :=
    (hφ.comp (stronglyMeasurable_condExp (m := I.sigma₂)).measurable).stronglyMeasurable
  have b1 : ∀ᵐ p ∂I.law, |φ (I.report₁ p)| ≤ C := by
    filter_upwards [hr1] with p h; exact hφb _ h
  have b2 : ∀ᵐ p ∂I.law, |φ (I.report₂ p)| ≤ C := by
    filter_upwards [hr2] with p h; exact hφb _ h
  have Z1 := gen_zero I I.sigma₁ (sigma₁_le_sigma₁₂ I) _ s1 C b1
  have Z2 := gen_zero I I.sigma₂ (sigma₂_le_sigma₁₂ I) _ s2 C b2
  have a1 : AEStronglyMeasurable I.report₁ I.law :=
    (stronglyMeasurable_condExp.mono h1le).aestronglyMeasurable
  have a2 : AEStronglyMeasurable I.report₂ I.law :=
    (stronglyMeasurable_condExp.mono h2le).aestronglyMeasurable
  have aB : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono (sigma₁₂_le I)).aestronglyMeasurable
  have ap1 : AEStronglyMeasurable (fun p => φ (I.report₁ p)) I.law := (s1.mono h1le).aestronglyMeasurable
  have ap2 : AEStronglyMeasurable (fun p => φ (I.report₂ p)) I.law := (s2.mono h2le).aestronglyMeasurable
  have k1 : Integrable (fun p => φ (I.report₁ p) * (I.report₁ p - I.bayes p)) I.law :=
    int_of_bdd I (ap1.mul (a1.sub aB)) (2 * C) (by
      filter_upwards [hr1, hB01, b1] with p h1 h2 h3
      change I.report₁ p ∈ _ at h1; change I.bayes p ∈ _ at h2
      rw [abs_mul]
      have : |I.report₁ p - I.bayes p| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [abs_nonneg (φ (I.report₁ p)), abs_nonneg (I.report₁ p - I.bayes p)])
  have k2 : Integrable (fun p => φ (I.report₂ p) * (I.report₂ p - I.bayes p)) I.law :=
    int_of_bdd I (ap2.mul (a2.sub aB)) (2 * C) (by
      filter_upwards [hr2, hB01, b2] with p h1 h2 h3
      change I.report₂ p ∈ _ at h1; change I.bayes p ∈ _ at h2
      rw [abs_mul]
      have : |I.report₂ p - I.bayes p| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [abs_nonneg (φ (I.report₂ p)), abs_nonneg (I.report₂ p - I.bayes p)])
  have kc : Integrable (fun _ : Bool × I.S₁ × I.S₂ => (1:ℝ) / 4) I.law := integrable_const _
  have j1 : Integrable (fun p => 1 / 4 - φ (I.report₁ p) * (I.report₁ p - I.bayes p)) I.law := kc.sub k1
  have kR : Integrable (fun p => 1 / 4 - φ (I.report₁ p) * (I.report₁ p - I.bayes p)
      - φ (I.report₂ p) * (I.report₂ p - I.bayes p)) I.law := j1.sub k2
  have hmeas : AEStronglyMeasurable (fun p => (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2) I.law := by
    have : AEStronglyMeasurable (fun p => f (I.report₁ p) (I.report₂ p)) I.law :=
      (hfm.comp_aemeasurable (a1.aemeasurable.prodMk a2.aemeasurable)).aestronglyMeasurable
    exact (this.sub aB).pow 2
  calc ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, (1 / 4 - φ (I.report₁ p) * (I.report₁ p - I.bayes p)
          - φ (I.report₂ p) * (I.report₂ p - I.bayes p)) ∂I.law := by
        refine integral_mono_ae ?_ kR ?_
        · refine int_of_bdd I hmeas 4 ?_
          filter_upwards [hr1, hr2, hB01] with p h1 h2 h3
          change I.report₁ p ∈ _ at h1; change I.report₂ p ∈ _ at h2; change I.bayes p ∈ _ at h3
          have := hf _ h1 _ h2
          rw [abs_le]; constructor <;> nlinarith [h3.1, h3.2, this.1, this.2]
        · filter_upwards [hr1, hr2, hB01] with p h1 h2 h3
          change I.report₁ p ∈ _ at h1; change I.report₂ p ∈ _ at h2; change I.bayes p ∈ _ at h3
          obtain ⟨c0, c1⟩ := hc _ h1 _ h2
          set y := f (I.report₁ p) (I.report₂ p)
          set a := I.report₁ p; set b := I.report₂ p; set B := I.bayes p
          have hconv : (y - B) ^ 2 = (1 - B) * y ^ 2 + B * (1 - y) ^ 2 - B * (1 - B) := by ring
          have e : 1 / 4 - φ a * (a - B) - φ b * (b - B) =
              (1 - B) * (1 / 4 - φ a * a - φ b * b) +
                B * (1 / 4 + φ a * (1 - a) + φ b * (1 - b)) := by ring
          rw [hconv, e]
          have hB0 := h3.1; have hB1 := h3.2
          nlinarith [mul_le_mul_of_nonneg_left c0 (sub_nonneg.2 hB1), mul_le_mul_of_nonneg_left c1 hB0,
            mul_nonneg hB0 (sub_nonneg.2 hB1)]
    _ = 1 / 4 := by
        rw [integral_sub j1 k2, integral_sub kc k1]
        rw [show (∫ p, φ (I.report₁ p) * (I.report₁ p - I.bayes p) ∂I.law) = 0 from Z1,
          show (∫ p, φ (I.report₂ p) * (I.report₂ p - I.bayes p) ∂I.law) = 0 from Z2]
        simp

/-! ### the geometric mean -/

noncomputable def gphi (x : ℝ) : ℝ := (1 - 2 * x) / (1 + 4 * x - 4 * x ^ 2)

lemma den_pos {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < 1 + 4 * x - 4 * x ^ 2 := by
  nlinarith [hx.1, hx.2]

lemma gphi_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |gphi x| ≤ 1 := by
  have hd := den_pos hx
  unfold gphi; rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

lemma measurable_gphi : Measurable gphi := by
  unfold gphi; fun_prop

lemma b1_pos {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ -(32 * p ^ 6 - 160 * p ^ 5 + 312 * p ^ 4 - 296 * p ^ 3 + 136 * p ^ 2 - 24 * p - 1) / 4 := by
  have hq : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  nlinarith [mul_nonneg hq hq, mul_nonneg (mul_nonneg hq hq) hq, sq_nonneg (p - 1 / 2),
    mul_nonneg hq (sq_nonneg (p - 1 / 2)), mul_nonneg h0 hq, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - p) hq,
    pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]

lemma G1_nonneg (x₁ x₂ p : ℝ) (hp2 : p ^ 2 = x₁ * x₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 ≤ x₁ + x₂ - 2 * p) (hL : x₁ + x₂ - 2 * p ≤ (1 - p) ^ 2) :
    0 ≤ (1 / 4 - (1 - p) ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        + (1 - 2 * x₁) * (1 - x₁) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        + (1 - 2 * x₂) * (1 - x₂) * (1 + 4 * x₁ - 4 * x₁ ^ 2)  := by
  set d := x₁ + x₂ - 2 * p with hd_def
  set c0 := -(2 * p - 1) ^ 2 * (4 * p ^ 2 - 8 * p + 5) * (4 * p ^ 2 - 4 * p - 1) / 4 with hc0
  set c1 := 2 * (8 * p ^ 4 - 8 * p ^ 3 - 2 * p ^ 2 + 6 * p - 1) with hc1
  set c2 := 4 * p ^ 2 - 8 * p + 1 with hc2
  have e : (1 / 4 - (1 - p) ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
      + (1 - 2 * x₁) * (1 - x₁) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
      + (1 - 2 * x₂) * (1 - x₂) * (1 + 4 * x₁ - 4 * x₁ ^ 2) = c0 + c1 * d + c2 * d ^ 2 := by
    rw [hd_def, hc0, hc1, hc2]
    linear_combination (16*p^4 - 32*p^3 + 16*p^2*x₁*x₂ - 16*p^2*x₁ - 16*p^2*x₂ + 52*p^2
      - 32*p*x₁*x₂ + 32*p*x₁ + 32*p*x₂ - 48*p + 28*x₁*x₂ - 32*x₁ - 32*x₂ + 38) * hp2
  rw [e]
  have h4 : 4 * p ^ 2 - 4 * p - 1 ≤ 0 := by nlinarith
  have hc0n : 0 ≤ c0 := by
    have := mul_nonneg (mul_nonneg (sq_nonneg (2 * p - 1))
      (by nlinarith : (0:ℝ) ≤ 4 * p ^ 2 - 8 * p + 5)) (neg_nonneg.2 h4)
    rw [hc0]; nlinarith
  set Lq := (1 - p) ^ 2 with hLq
  have hb1 : 0 ≤ c0 + c1 * Lq / 2 := by
    have := b1_pos hp0 hp1
    have e1 : c0 + c1 * Lq / 2 =
        -(32 * p ^ 6 - 160 * p ^ 5 + 312 * p ^ 4 - 296 * p ^ 3 + 136 * p ^ 2 - 24 * p - 1) / 4 := by
      rw [hc0, hc1, hLq]; ring
    rw [e1]; exact this
  have hb2 : 0 ≤ c0 + c1 * Lq + c2 * Lq ^ 2 := by
    have e2 : c0 + c1 * Lq + c2 * Lq ^ 2 =
        (2 * p ^ 2 - 2 * p + 1) * (p * (1 - p) * (10 - 8 * p ^ 2) + 1) / 4 := by
      rw [hc0, hc1, hc2, hLq]; ring
    rw [e2]
    have : 0 ≤ p * (1 - p) * (10 - 8 * p ^ 2) := by
      apply mul_nonneg (mul_nonneg hp0 (by linarith)); nlinarith
    have e3 : 2 * p ^ 2 - 2 * p + 1 = ((2 * p - 1) ^ 2 + 1) / 2 := by ring
    rw [e3]
    positivity
  -- Bernstein: Lq^2 * G = c0 (Lq-d)^2 + 2 b1 d (Lq-d) + b2 d^2
  have hB : Lq ^ 2 * (c0 + c1 * d + c2 * d ^ 2) =
      c0 * (Lq - d) ^ 2 + 2 * (c0 + c1 * Lq / 2) * d * (Lq - d) + (c0 + c1 * Lq + c2 * Lq ^ 2) * d ^ 2 := by
    ring
  rcases eq_or_lt_of_le (sq_nonneg (1 - p) : (0:ℝ) ≤ Lq) with hL0 | hLpos
  · have : d = 0 := le_antisymm (by linarith) hd
    rw [this]; simpa using hc0n
  · have hRHS : 0 ≤ c0 * (Lq - d) ^ 2 + 2 * (c0 + c1 * Lq / 2) * d * (Lq - d) +
        (c0 + c1 * Lq + c2 * Lq ^ 2) * d ^ 2 := by
      have hLd : 0 ≤ Lq - d := by linarith
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb1) hd) hLd
      have := mul_nonneg hc0n (sq_nonneg (Lq - d))
      have := mul_nonneg hb2 (sq_nonneg d)
      linarith
    rw [← hB] at hRHS
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg (pow_pos hLpos 2) hneg
    linarith

lemma geo_pt {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt (x₁ * x₂) ^ 2 ≤ 1 / 4 - gphi x₁ * x₁ - gphi x₂ * x₂ ∧
    (1 - Real.sqrt (x₁ * x₂)) ^ 2 ≤ 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) := by
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  set p := Real.sqrt (x₁ * x₂) with hp_def
  have hp2 : p ^ 2 = x₁ * x₂ := Real.sq_sqrt (mul_nonneg a0 b0)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp1 : p ≤ 1 := by rw [hp_def, Real.sqrt_le_one]; nlinarith
  have hd : 0 ≤ x₁ + x₂ - 2 * p := by
    have e : x₁ + x₂ - 2 * p = (Real.sqrt x₁ - Real.sqrt x₂) ^ 2 := by
      rw [hp_def, Real.sqrt_mul a0, sub_sq, Real.sq_sqrt a0, Real.sq_sqrt b0]; ring
    rw [e]; positivity
  have hL : x₁ + x₂ - 2 * p ≤ (1 - p) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)]
  have D1 := den_pos ⟨a0, a1⟩; have D2 := den_pos ⟨b0, b1⟩
  set d := x₁ + x₂ - 2 * p with hd_def
  constructor
  · -- G0 ≥ 0
    have key : 0 ≤ (1 / 4 - p ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
        - (1 - 2 * x₁) * x₁ * (1 + 4 * x₂ - 4 * x₂ ^ 2) - (1 - 2 * x₂) * x₂ * (1 + 4 * x₁ - 4 * x₁ ^ 2) := by
      have e : (1 / 4 - p ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
          - (1 - 2 * x₁) * x₁ * (1 + 4 * x₂ - 4 * x₂ ^ 2) - (1 - 2 * x₂) * x₂ * (1 + 4 * x₁ - 4 * x₁ ^ 2) =
          -(2 * p - 1) ^ 2 * (4 * p ^ 2 + 1) * (4 * p ^ 2 - 4 * p - 1) / 4 +
            4 * p * (p + 1) * (4 * p ^ 2 + 1) * d + (4 * p ^ 2 + 1) * d ^ 2 := by
        rw [hd_def]
        linear_combination (16*p^4 + 16*p^2*x₁*x₂ - 16*p^2*x₁ - 16*p^2*x₂ + 36*p^2 + 12*x₁*x₂ - 8*x₁ - 8*x₂ + 6) * hp2
      rw [e]
      have h4 : 4 * p ^ 2 - 4 * p - 1 ≤ 0 := by nlinarith
      have : 0 ≤ -(2 * p - 1) ^ 2 * (4 * p ^ 2 + 1) * (4 * p ^ 2 - 4 * p - 1) / 4 := by
        have := mul_nonneg (mul_nonneg (sq_nonneg (2 * p - 1)) (by positivity : (0:ℝ) ≤ 4 * p ^ 2 + 1))
          (neg_nonneg.2 h4)
        nlinarith
      positivity
    have e2 : 1 / 4 - gphi x₁ * x₁ - gphi x₂ * x₂ - p ^ 2 =
        ((1 / 4 - p ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
          - (1 - 2 * x₁) * x₁ * (1 + 4 * x₂ - 4 * x₂ ^ 2) - (1 - 2 * x₂) * x₂ * (1 + 4 * x₁ - 4 * x₁ ^ 2)) /
          ((1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)) := by
      unfold gphi; field_simp; ring
    have : 0 ≤ 1 / 4 - gphi x₁ * x₁ - gphi x₂ * x₂ - p ^ 2 := by rw [e2]; positivity
    linarith
  · -- G1 ≥ 0
    have key := G1_nonneg x₁ x₂ p hp2 hp0 hp1 hd hL
    have e2 : 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) - (1 - p) ^ 2 =
        ((1 / 4 - (1 - p) ^ 2) * (1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
          + (1 - 2 * x₁) * (1 - x₁) * (1 + 4 * x₂ - 4 * x₂ ^ 2)
          + (1 - 2 * x₂) * (1 - x₂) * (1 + 4 * x₁ - 4 * x₁ ^ 2)) /
          ((1 + 4 * x₁ - 4 * x₁ ^ 2) * (1 + 4 * x₂ - 4 * x₂ ^ 2)) := by
      unfold gphi; field_simp; ring
    have : 0 ≤ 1 / 4 + gphi x₁ * (1 - x₁) + gphi x₂ * (1 - x₂) - (1 - p) ^ 2 := by rw [e2]; positivity
    linarith

end MultCert

theorem RegGen_multiplier_certificate_aux :
    (∀ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (C : ℝ), IsAggFn f → Measurable (Function.uncurry f) →
      Measurable φ → (∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ 1 / 4 - φ x₁ * x₁ - φ x₂ * x₂ ∧
        (1 - f x₁ x₂) ^ 2 ≤ 1 / 4 + φ x₁ * (1 - x₁) + φ x₂ * (1 - x₂)) →
      RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (x₁ * x₂)) = ((1 / 4 : ℝ) : EReal) := by
  have main : ∀ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (C : ℝ), IsAggFn f → Measurable (Function.uncurry f) →
      Measurable φ → (∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ 1 / 4 - φ x₁ * x₁ - φ x₂ * x₂ ∧
        (1 - f x₁ x₂) ^ 2 ≤ 1 / 4 + φ x₁ * (1 - x₁) + φ x₂ * (1 - x₂)) →
      RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal) := fun f φ C hf hfm hφ hφb hc =>
    iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (MultCert.regret_le I f φ C hf hfm hφ hφb hc)
  refine ⟨main, le_antisymm (main _ MultCert.gphi 1 ?_ ?_ MultCert.measurable_gphi
    (fun x hx => MultCert.gphi_abs hx) (fun x₁ h₁ x₂ h₂ => MultCert.geo_pt h₁ h₂)) ?_⟩
  · intro a ha b hb
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_le_one]; nlinarith [ha.1, ha.2, hb.1, hb.2]
  · have : Continuous (Function.uncurry fun x₁ x₂ : ℝ => Real.sqrt (x₁ * x₂)) := by
      unfold Function.uncurry; fun_prop
    exact this.measurable
  · have h := (RegGen_ge_diag.{u} (fun x₁ x₂ => Real.sqrt (x₁ * x₂)) (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    nlinarith [sq_nonneg (Real.sqrt ((1:ℝ) / 2 * (1 / 2)) - 1 / 2)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (C : ℝ), IsAggFn f → Measurable (Function.uncurry f) →
      Measurable φ → (∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ 1 / 4 - φ x₁ * x₁ - φ x₂ * x₂ ∧
        (1 - f x₁ x₂) ^ 2 ≤ 1 / 4 + φ x₁ * (1 - x₁) + φ x₂ * (1 - x₂)) →
      RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (x₁ * x₂)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_multiplier_certificate_aux.{u}
