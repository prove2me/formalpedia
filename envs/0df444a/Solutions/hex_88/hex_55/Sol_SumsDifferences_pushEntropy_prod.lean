-- Prove2me | solution 1 for SumsDifferences.pushEntropy_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:52.217906+00:00
-- url     : https://prove2.me/submissions/de0090f0-7f9c-4fbf-9895-23ce23bd2620

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Theorems.hex_e3.hex_e7.Thm_SumsDifferences_pushWeight_prod
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight

section
set_option autoImplicit true
@[expose] public section
open Finset
namespace SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ] in
private theorem negMulLog_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x * y) = y * Real.negMulLog x + x * Real.negMulLog y := by
  rcases eq_or_lt_of_le hx with hx0 | hx0
  · simp [Real.negMulLog, ← hx0]
  rcases eq_or_lt_of_le hy with hy0 | hy0
  · simp [Real.negMulLog, ← hy0]
  · rw [Real.negMulLog, Real.negMulLog, Real.negMulLog,
      Real.log_mul (ne_of_gt hx0) (ne_of_gt hy0)]
    ring
end SumsDifferences
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s₁ : Finset ι} {s₂ : Finset κ} {p₁ : ι → ℝ} {p₂ : κ → ℝ}
    (h₁ : ∀ i ∈ s₁, 0 ≤ p₁ i) (h₂ : ∀ j ∈ s₂, 0 ≤ p₂ j)
    (hs₁ : ∑ i ∈ s₁, p₁ i = 1) (hs₂ : ∑ j ∈ s₂, p₂ j = 1) (f₁ : ι → α) (f₂ : κ → β) :
    pushEntropy (s₁ ×ˢ s₂) (fun z => p₁ z.1 * p₂ z.2) (fun z => (f₁ z.1, f₂ z.2))
      = pushEntropy s₁ p₁ f₁ + pushEntropy s₂ p₂ f₂ := by
  classical
  have himg : (s₁ ×ˢ s₂).image (fun z => (f₁ z.1, f₂ z.2)) = (s₁.image f₁) ×ˢ (s₂.image f₂) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨z, hz, h1, h2⟩
      exact ⟨⟨z.1, hz.1, h1⟩, ⟨z.2, hz.2, h2⟩⟩
    · rintro ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
      exact ⟨(i, j), ⟨hi, hj⟩, h1, h2⟩
  have hw₁ : ∀ a, 0 ≤ pushWeight s₁ p₁ f₁ a := fun a => pushWeight_nonneg h₁ a
  have hw₂ : ∀ b, 0 ≤ pushWeight s₂ p₂ f₂ b := fun b => pushWeight_nonneg h₂ b
  have hm₁ : ∑ a ∈ s₁.image f₁, pushWeight s₁ p₁ f₁ a = 1 := by rw [sum_pushWeight, hs₁]
  have hm₂ : ∑ b ∈ s₂.image f₂, pushWeight s₂ p₂ f₂ b = 1 := by rw [sum_pushWeight, hs₂]
  rw [pushEntropy, himg, entropy, Finset.sum_product]
  have : ∀ a ∈ s₁.image f₁, ∑ b ∈ s₂.image f₂,
      Real.negMulLog (pushWeight (s₁ ×ˢ s₂) (fun z => p₁ z.1 * p₂ z.2)
        (fun z => (f₁ z.1, f₂ z.2)) (a, b))
      = Real.negMulLog (pushWeight s₁ p₁ f₁ a)
        + pushWeight s₁ p₁ f₁ a * entropy (s₂.image f₂) (pushWeight s₂ p₂ f₂) := by
    intro a _
    have : ∀ b ∈ s₂.image f₂, Real.negMulLog (pushWeight (s₁ ×ˢ s₂)
        (fun z => p₁ z.1 * p₂ z.2) (fun z => (f₁ z.1, f₂ z.2)) (a, b))
        = pushWeight s₂ p₂ f₂ b * Real.negMulLog (pushWeight s₁ p₁ f₁ a)
          + pushWeight s₁ p₁ f₁ a * Real.negMulLog (pushWeight s₂ p₂ f₂ b) := by
      intro b _
      rw [pushWeight_prod, negMulLog_mul (hw₁ a) (hw₂ b)]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hm₂, one_mul,
      ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul, hm₁, one_mul]
  rfl
end SumsDifferences
