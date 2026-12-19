-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_quadratic_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:04:31.747233+00:00
-- url     : https://prove2.me/submissions/f159b356-0994-4cf6-bfa0-f1e4a4aba0a4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u
namespace PriorAgnosticAgg
open MeasureTheory

namespace QuadCert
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
lemma cross_zero (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    ∫ p, (2 * condExp m I.law I.theta p - 1) * (condExp m I.law I.theta p - I.bayes p) ∂I.law = 0 := by
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans (sigma₁₂_le I)
  set r := condExp m I.law I.theta with hr_def
  set B := I.bayes with hB_def
  have hrm : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have hBm : StronglyMeasurable[I.sigma₁₂] B := stronglyMeasurable_condExp
  have hra : AEStronglyMeasurable r I.law := (hrm.mono hm0).aestronglyMeasurable
  have hBa : AEStronglyMeasurable B I.law := (hBm.mono (sigma₁₂_le I)).aestronglyMeasurable
  have hr01 := condExp_theta_mem I m hm0
  have hB01 : ∀ᵐ p ∂I.law, B p ∈ Set.Icc (0:ℝ) 1 := condExp_theta_mem I I.sigma₁₂ (sigma₁₂_le I)
  have hrB : ∀ᵐ p ∂I.law, |r p| ≤ 1 ∧ |B p| ≤ 1 := by
    filter_upwards [hr01, hB01] with p h1 h2
    exact ⟨abs_le.2 ⟨by linarith [h1.1], h1.2⟩, abs_le.2 ⟨by linarith [h2.1], h2.2⟩⟩
  have iB : Integrable B I.law := integrable_condExp
  have ir : Integrable r I.law := integrable_condExp
  -- E[B | m] = r
  have tower : condExp m I.law B =ᵐ[I.law] r :=
    condExp_condExp_of_le (μ := I.law) (f := I.theta) hm (sigma₁₂_le I)
  have hsub : condExp m I.law (fun p => r p - B p) =ᵐ[I.law] 0 := by
    have e := condExp_sub (m := m) (μ := I.law) ir iB
    have er : condExp m I.law r = r := condExp_of_stronglyMeasurable hm0 hrm ir
    filter_upwards [e, tower] with p h1 h2
    have : (fun p => r p - B p) = r - B := rfl
    rw [this, h1]; simp [er, h2]
  -- E[(2r-1)(r-B)] = 0
  have hg : StronglyMeasurable[m] (fun p => 2 * r p - 1) :=
    (hrm.const_mul 2).sub stronglyMeasurable_const
  have ig : Integrable (fun p => (2 * r p - 1) * (r p - B p)) I.law :=
    int_of_bdd I (((hra.const_mul 2).sub aestronglyMeasurable_const).mul (hra.sub hBa)) 6
      (by filter_upwards [hrB] with p ⟨h1, h2⟩
          rw [abs_mul]
          have a1 : |2 * r p - 1| ≤ 3 := by
            rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
          have a2 : |r p - B p| ≤ 2 := by
            rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          nlinarith [abs_nonneg (2 * r p - 1), abs_nonneg (r p - B p)])
  have isub : Integrable (fun p => r p - B p) I.law := ir.sub iB
  have zero : ∫ p, (2 * r p - 1) * (r p - B p) ∂I.law = 0 := by
    rw [← integral_condExp hm0, show (fun p => (2 * r p - 1) * (r p - B p)) =
      (fun p => 2 * r p - 1) * (fun p => r p - B p) from rfl]
    have := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := I.law) hg ig isub
    have h0 : (fun p => 2 * r p - 1) * I.law[fun p => r p - B p | m] =ᵐ[I.law] (fun _ => (0:ℝ)) := by
      filter_upwards [hsub] with p hp
      simp only [Pi.mul_apply, hp, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae (this.trans h0)]
    simp
  exact zero

lemma regret_le (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ (x₁ - 1 / 4) ^ 2 + (x₂ - 1 / 4) ^ 2 + 1 / 8 ∧
      (1 - f x₁ x₂) ^ 2 ≤ (x₁ - 3 / 4) ^ 2 + (x₂ - 3 / 4) ^ 2 + 1 / 8) :
    regret f I ≤ 1 / 4 := by
  rw [lemma_2_1 _ hf hfm I]
  have h1le := (sigma₁_le_sigma₁₂ I).trans (sigma₁₂_le I)
  have h2le := (sigma₂_le_sigma₁₂ I).trans (sigma₁₂_le I)
  have Z1 := cross_zero I I.sigma₁ (sigma₁_le_sigma₁₂ I)
  have Z2 := cross_zero I I.sigma₂ (sigma₂_le_sigma₁₂ I)
  have hr1 := condExp_theta_mem I I.sigma₁ h1le
  have hr2 := condExp_theta_mem I I.sigma₂ h2le
  have hB01 := condExp_theta_mem I I.sigma₁₂ (sigma₁₂_le I)
  have a1 : AEStronglyMeasurable I.report₁ I.law :=
    (stronglyMeasurable_condExp.mono h1le).aestronglyMeasurable
  have a2 : AEStronglyMeasurable I.report₂ I.law :=
    (stronglyMeasurable_condExp.mono h2le).aestronglyMeasurable
  have aB : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono (sigma₁₂_le I)).aestronglyMeasurable
  have k1 : Integrable (fun p => (2 * I.report₁ p - 1) * (I.report₁ p - I.bayes p)) I.law :=
    int_of_bdd I (((a1.const_mul 2).sub aestronglyMeasurable_const).mul (a1.sub aB)) 6 (by
      filter_upwards [hr1, hB01] with p h1 h2
      change I.report₁ p ∈ _ at h1; change I.bayes p ∈ _ at h2
      rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2])
  have k2 : Integrable (fun p => (2 * I.report₂ p - 1) * (I.report₂ p - I.bayes p)) I.law :=
    int_of_bdd I (((a2.const_mul 2).sub aestronglyMeasurable_const).mul (a2.sub aB)) 6 (by
      filter_upwards [hr2, hB01] with p h1 h2
      change I.report₂ p ∈ _ at h1; change I.bayes p ∈ _ at h2
      rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2])
  have kc : Integrable (fun _ : Bool × I.S₁ × I.S₂ => (1:ℝ) / 4) I.law := integrable_const _
  have kR : Integrable (fun p => 1 / 4 + (1 / 2) * ((2 * I.report₁ p - 1) * (I.report₁ p - I.bayes p))
      + (1 / 2) * ((2 * I.report₂ p - 1) * (I.report₂ p - I.bayes p))) I.law :=
    (kc.add (k1.const_mul _)).add (k2.const_mul _)
  have hmeas : AEStronglyMeasurable (fun p => (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2) I.law := by
    have : AEStronglyMeasurable (fun p => f (I.report₁ p) (I.report₂ p)) I.law :=
      (hfm.comp_aemeasurable (a1.aemeasurable.prodMk a2.aemeasurable)).aestronglyMeasurable
    exact (this.sub aB).pow 2
  calc ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, (1 / 4 + (1 / 2) * ((2 * I.report₁ p - 1) * (I.report₁ p - I.bayes p))
          + (1 / 2) * ((2 * I.report₂ p - 1) * (I.report₂ p - I.bayes p))) ∂I.law := by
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
          have e : 1 / 4 + 1 / 2 * ((2 * a - 1) * (a - B)) + 1 / 2 * ((2 * b - 1) * (b - B)) =
              (1 - B) * ((a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 + 1 / 8) +
                B * ((a - 3 / 4) ^ 2 + (b - 3 / 4) ^ 2 + 1 / 8) := by ring
          rw [hconv, e]
          have hB0 := h3.1; have hB1 := h3.2
          nlinarith [mul_le_mul_of_nonneg_left c0 (sub_nonneg.2 hB1), mul_le_mul_of_nonneg_left c1 hB0,
            mul_nonneg hB0 (sub_nonneg.2 hB1)]
    _ = 1 / 4 := by
        have j1 : Integrable (fun p => 1 / 4 + (1 / 2) * ((2 * I.report₁ p - 1) *
            (I.report₁ p - I.bayes p))) I.law := kc.add (k1.const_mul _)
        have j2 : Integrable (fun p => (1 / 2) * ((2 * I.report₂ p - 1) *
            (I.report₂ p - I.bayes p))) I.law := k2.const_mul _
        have j3 : Integrable (fun p => (1 / 2) * ((2 * I.report₁ p - 1) *
            (I.report₁ p - I.bayes p))) I.law := k1.const_mul _
        rw [integral_add j1 j2, integral_add kc j3, integral_const_mul, integral_const_mul]
        change _ + 1 / 2 * ∫ p, (2 * I.law[I.theta | I.sigma₁] p - 1) *
            (I.law[I.theta | I.sigma₁] p - I.bayes p) ∂I.law +
          1 / 2 * ∫ p, (2 * I.law[I.theta | I.sigma₂] p - 1) *
            (I.law[I.theta | I.sigma₂] p - I.bayes p) ∂I.law = _
        rw [Z1, Z2]; simp

end QuadCert

theorem RegGen_quadratic_certificate_aux :
    (∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ (x₁ - 1 / 4) ^ 2 + (x₂ - 1 / 4) ^ 2 + 1 / 8 ∧
        (1 - f x₁ x₂) ^ 2 ≤ (x₁ - 3 / 4) ^ 2 + (x₂ - 3 / 4) ^ 2 + 1 / 8) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) = ((1 / 4 : ℝ) : EReal) := by
  have main : ∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ (x₁ - 1 / 4) ^ 2 + (x₂ - 1 / 4) ^ 2 + 1 / 8 ∧
        (1 - f x₁ x₂) ^ 2 ≤ (x₁ - 3 / 4) ^ 2 + (x₂ - 3 / 4) ^ 2 + 1 / 8) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
    intro f hf hfm hc
    refine le_antisymm (iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (QuadCert.regret_le I f hf hfm hc)) ?_
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]
  refine ⟨main, main _ ?_ ?_ ?_⟩
  · intro a ha b hb
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sqrt_le_one]
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  · have : Continuous (Function.uncurry fun x₁ x₂ : ℝ => Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) := by
      unfold Function.uncurry; fun_prop
    exact this.measurable
  · intro a ha b hb
    have hq : 0 ≤ (a ^ 2 + b ^ 2) / 2 := by positivity
    have hs := Real.sq_sqrt hq
    have hs0 := Real.sqrt_nonneg ((a ^ 2 + b ^ 2) / 2)
    -- sqrt ≥ arithmetic mean
    have hge : (a + b) / 2 ≤ Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (a - b)]
    have hle1 : Real.sqrt ((a ^ 2 + b ^ 2) / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [ha.1, ha.2, hb.1, hb.2]
    constructor
    · rw [hs]; nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
    · have h1 : 0 ≤ 1 - Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by linarith
      have h2 : 1 - Real.sqrt ((a ^ 2 + b ^ 2) / 2) ≤ 1 - (a + b) / 2 := by linarith
      nlinarith [mul_le_mul h2 h2 h1 (by linarith [ha.2, hb.2] : (0:ℝ) ≤ 1 - (a + b) / 2),
        sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ (x₁ - 1 / 4) ^ 2 + (x₂ - 1 / 4) ^ 2 + 1 / 8 ∧
        (1 - f x₁ x₂) ^ 2 ≤ (x₁ - 3 / 4) ^ 2 + (x₂ - 3 / 4) ^ 2 + 1 / 8) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_quadratic_certificate_aux.{u}
