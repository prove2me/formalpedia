-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_multiplier_certificate_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:36:48.487392+00:00
-- url     : https://prove2.me/submissions/6a915d52-e25c-4c6b-b87c-5070f5c091d5

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1

universe u
namespace PriorAgnosticAgg
open MeasureTheory

namespace MultCert2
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

lemma regret_le (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (C V : ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) (hψb : ∀ x ∈ Set.Icc (0:ℝ) 1, |ψ x| ≤ C)
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ V - φ x₁ * x₁ - ψ x₂ * x₂ ∧
      (1 - f x₁ x₂) ^ 2 ≤ V + φ x₁ * (1 - x₁) + ψ x₂ * (1 - x₂)) :
    regret f I ≤ V := by
  rw [lemma_2_1 _ hf hfm I]
  have h1le := (sigma₁_le_sigma₁₂ I).trans (sigma₁₂_le I)
  have h2le := (sigma₂_le_sigma₁₂ I).trans (sigma₁₂_le I)
  have hr1 := condExp_theta_mem I I.sigma₁ h1le
  have hr2 := condExp_theta_mem I I.sigma₂ h2le
  have hB01 := condExp_theta_mem I I.sigma₁₂ (sigma₁₂_le I)
  have s1 : StronglyMeasurable[I.sigma₁] (fun p => φ (I.report₁ p)) :=
    (hφ.comp (stronglyMeasurable_condExp (m := I.sigma₁)).measurable).stronglyMeasurable
  have s2 : StronglyMeasurable[I.sigma₂] (fun p => ψ (I.report₂ p)) :=
    (hψ.comp (stronglyMeasurable_condExp (m := I.sigma₂)).measurable).stronglyMeasurable
  have b1 : ∀ᵐ p ∂I.law, |φ (I.report₁ p)| ≤ C := by
    filter_upwards [hr1] with p h; exact hφb _ h
  have b2 : ∀ᵐ p ∂I.law, |ψ (I.report₂ p)| ≤ C := by
    filter_upwards [hr2] with p h; exact hψb _ h
  have Z1 := gen_zero I I.sigma₁ (sigma₁_le_sigma₁₂ I) _ s1 C b1
  have Z2 := gen_zero I I.sigma₂ (sigma₂_le_sigma₁₂ I) _ s2 C b2
  have a1 : AEStronglyMeasurable I.report₁ I.law :=
    (stronglyMeasurable_condExp.mono h1le).aestronglyMeasurable
  have a2 : AEStronglyMeasurable I.report₂ I.law :=
    (stronglyMeasurable_condExp.mono h2le).aestronglyMeasurable
  have aB : AEStronglyMeasurable I.bayes I.law :=
    (stronglyMeasurable_condExp.mono (sigma₁₂_le I)).aestronglyMeasurable
  have ap1 : AEStronglyMeasurable (fun p => φ (I.report₁ p)) I.law := (s1.mono h1le).aestronglyMeasurable
  have ap2 : AEStronglyMeasurable (fun p => ψ (I.report₂ p)) I.law := (s2.mono h2le).aestronglyMeasurable
  have k1 : Integrable (fun p => φ (I.report₁ p) * (I.report₁ p - I.bayes p)) I.law :=
    int_of_bdd I (ap1.mul (a1.sub aB)) (2 * C) (by
      filter_upwards [hr1, hB01, b1] with p h1 h2 h3
      change I.report₁ p ∈ _ at h1; change I.bayes p ∈ _ at h2
      rw [abs_mul]
      have : |I.report₁ p - I.bayes p| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [abs_nonneg (φ (I.report₁ p)), abs_nonneg (I.report₁ p - I.bayes p)])
  have k2 : Integrable (fun p => ψ (I.report₂ p) * (I.report₂ p - I.bayes p)) I.law :=
    int_of_bdd I (ap2.mul (a2.sub aB)) (2 * C) (by
      filter_upwards [hr2, hB01, b2] with p h1 h2 h3
      change I.report₂ p ∈ _ at h1; change I.bayes p ∈ _ at h2
      rw [abs_mul]
      have : |I.report₂ p - I.bayes p| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      nlinarith [abs_nonneg (ψ (I.report₂ p)), abs_nonneg (I.report₂ p - I.bayes p)])
  have kc : Integrable (fun _ : Bool × I.S₁ × I.S₂ => V) I.law := integrable_const _
  have j1 : Integrable (fun p => V - φ (I.report₁ p) * (I.report₁ p - I.bayes p)) I.law := kc.sub k1
  have kR : Integrable (fun p => V - φ (I.report₁ p) * (I.report₁ p - I.bayes p)
      - ψ (I.report₂ p) * (I.report₂ p - I.bayes p)) I.law := j1.sub k2
  have hmeas : AEStronglyMeasurable (fun p => (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2) I.law := by
    have : AEStronglyMeasurable (fun p => f (I.report₁ p) (I.report₂ p)) I.law :=
      (hfm.comp_aemeasurable (a1.aemeasurable.prodMk a2.aemeasurable)).aestronglyMeasurable
    exact (this.sub aB).pow 2
  calc ∫ p, (f (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, (V - φ (I.report₁ p) * (I.report₁ p - I.bayes p)
          - ψ (I.report₂ p) * (I.report₂ p - I.bayes p)) ∂I.law := by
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
          have e : V - φ a * (a - B) - ψ b * (b - B) =
              (1 - B) * (V - φ a * a - ψ b * b) +
                B * (V + φ a * (1 - a) + ψ b * (1 - b)) := by ring
          rw [hconv, e]
          have hB0 := h3.1; have hB1 := h3.2
          nlinarith [mul_le_mul_of_nonneg_left c0 (sub_nonneg.2 hB1), mul_le_mul_of_nonneg_left c1 hB0,
            mul_nonneg hB0 (sub_nonneg.2 hB1)]
    _ = V := by
        rw [integral_sub j1 k2, integral_sub kc k1]
        rw [show (∫ p, φ (I.report₁ p) * (I.report₁ p - I.bayes p) ∂I.law) = 0 from Z1,
          show (∫ p, ψ (I.report₂ p) * (I.report₂ p - I.bayes p) ∂I.law) = 0 from Z2]
        simp

end MultCert2

/-- **Multiplier certificate with an arbitrary constant.** -/
theorem RegGen_multiplier_certificate_two_aux (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (C V : ℝ)
    (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) (hψb : ∀ x ∈ Set.Icc (0:ℝ) 1, |ψ x| ≤ C)
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ V - φ x₁ * x₁ - ψ x₂ * x₂ ∧
      (1 - f x₁ x₂) ^ 2 ≤ V + φ x₁ * (1 - x₁) + ψ x₂ * (1 - x₂)) :
    RegGen.{u} f ≤ ((V : ℝ) : EReal) :=
  iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (MultCert2.regret_le I f φ ψ C V hf hfm hφ hψ hφb hψb hc)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (C V : ℝ)
    (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) (hψb : ∀ x ∈ Set.Icc (0:ℝ) 1, |ψ x| ≤ C)
    (hc : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      f x₁ x₂ ^ 2 ≤ V - φ x₁ * x₁ - ψ x₂ * x₂ ∧
      (1 - f x₁ x₂) ^ 2 ≤ V + φ x₁ * (1 - x₁) + ψ x₂ * (1 - x₂)) :
    RegGen.{u} f ≤ ((V : ℝ) : EReal) :=
  RegGen_multiplier_certificate_two_aux.{u} f φ ψ C V hf hfm hφ hψ hφb hψb hc
