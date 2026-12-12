-- Prove2me | solution 1 for AnchorDensity.sharp_reciprocal_integral_minimum
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T11:11:50.412867+00:00
-- url     : https://prove2.me/submissions/1e4ccad4-42c7-48ff-842c-48420c05e3d6

import Mathlib

/-!
# Optimal density for a reciprocal-weight objective

The reciprocal-density integral is the assumed objective. In the dense-grid
Brownian-bridge model it is the integrated mean-square error up to a common
constant, with weight `a x = q x * (w x)^2`.
-/

open MeasureTheory

namespace AnchorDensity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The normalizing integral for objective weight `a` and acquisition cost `c`. -/
private noncomputable def normalizer (μ : Measure α) (a c : α → ℝ) : ℝ :=
  ∫ x, √(a x * c x) ∂μ

/-- The normalized density at budget `B`. -/
private noncomputable def optimalDensity (μ : Measure α) (a c : α → ℝ) (B : ℝ) (x : α) : ℝ :=
  B / normalizer μ a c * √(a x / c x)

private theorem sqrt_objective_mul_sqrt_cost {a c ρ : α → ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x)
    (hsupport : ∀ᵐ x ∂μ, 0 < a x → 0 < ρ x) :
    ∀ᵐ x ∂μ, √(a x / ρ x) * √(c x * ρ x) = √(a x * c x) := by
  filter_upwards [ha, hρ, hsupport] with x ha hρ hsupport
  rw [← Real.sqrt_mul (div_nonneg ha hρ)]
  congr 1
  by_cases hp : 0 < a x
  · field_simp [(hsupport hp).ne']
  · simp [le_antisymm (le_of_not_gt hp) ha]

private theorem reciprocal_integral_gap {a c ρ : α → ℝ} {B : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hsupport : ∀ᵐ x ∂μ, 0 < a x → 0 < ρ x)
    (hObjective : Integrable (fun x => a x / ρ x) μ)
    (hCost : Integrable (fun x => c x * ρ x) μ)
    (hNormalizer : Integrable (fun x => √(a x * c x)) μ)
    (hB : 0 < B) (hBudget : ∫ x, c x * ρ x ∂μ = B) :
    let k := normalizer μ a c / B
    Integrable (fun x => (√(a x / ρ x) - k * √(c x * ρ x)) ^ 2) μ ∧
    (∫ x, (√(a x / ρ x) - k * √(c x * ρ x)) ^ 2 ∂μ) =
      (∫ x, a x / ρ x ∂μ) - normalizer μ a c ^ 2 / B := by
  let k := normalizer μ a c / B
  have hCross := sqrt_objective_mul_sqrt_cost (c := c) ha hρ hsupport
  have hExpand : (fun x => (√(a x / ρ x) - k * √(c x * ρ x)) ^ 2) =ᵐ[μ]
      (fun x => a x / ρ x - (2 * k) * √(a x * c x) + k ^ 2 * (c x * ρ x)) := by
    filter_upwards [ha, hc, hρ, hCross] with x ha hc hρ hCross
    calc
      _ = √(a x / ρ x) ^ 2 - (2 * k) * (√(a x / ρ x) * √(c x * ρ x)) +
          k ^ 2 * √(c x * ρ x) ^ 2 := by ring
      _ = _ := by
        rw [Real.sq_sqrt (div_nonneg ha hρ), Real.sq_sqrt (mul_nonneg hc.le hρ), hCross]
  have hSub : Integrable (fun x => a x / ρ x - (2 * k) * √(a x * c x)) μ :=
    hObjective.sub (hNormalizer.const_mul (2 * k))
  change Integrable (fun x => (√(a x / ρ x) - k * √(c x * ρ x)) ^ 2) μ ∧ _
  refine ⟨(hSub.add (hCost.const_mul (k ^ 2))).congr hExpand.symm, ?_⟩
  rw [integral_congr_ae hExpand, integral_add hSub (hCost.const_mul (k ^ 2)),
    integral_sub hObjective (hNormalizer.const_mul (2 * k)),
    integral_const_mul, integral_const_mul, hBudget]
  change (∫ x, a x / ρ x ∂μ) - (2 * k) * normalizer μ a c + k ^ 2 * B =
    (∫ x, a x / ρ x ∂μ) - normalizer μ a c ^ 2 / B
  dsimp [k]
  field_simp [hB.ne']
  ring

/-- The weighted Cauchy–Schwarz lower bound at a prescribed positive budget.
Zero objective weight allows zero density, with the corresponding term `0 / 0 = 0`. -/
private theorem reciprocal_integral_lower_bound {a c ρ : α → ℝ} {B : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hsupport : ∀ᵐ x ∂μ, 0 < a x → 0 < ρ x)
    (hObjective : Integrable (fun x => a x / ρ x) μ)
    (hCost : Integrable (fun x => c x * ρ x) μ)
    (hNormalizer : Integrable (fun x => √(a x * c x)) μ)
    (hB : 0 < B) (hBudget : ∫ x, c x * ρ x ∂μ = B) :
    normalizer μ a c ^ 2 / B ≤ ∫ x, a x / ρ x ∂μ := by
  have hGap := (reciprocal_integral_gap ha hc hρ hsupport hObjective hCost hNormalizer hB hBudget).2
  rw [← sub_nonneg, ← hGap]
  exact integral_nonneg fun x => sq_nonneg _

private theorem cost_optimalDensity {a c : α → ℝ} {B : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hS : normalizer μ a c ≠ 0) :
    (fun x => c x * optimalDensity μ a c B x) =ᵐ[μ]
      (fun x => B / normalizer μ a c * √(a x * c x)) := by
  filter_upwards [ha, hc] with x ha hc
  simp only [optimalDensity, Real.sqrt_div ha, Real.sqrt_mul ha]
  have hRoot : 0 < √(c x) := Real.sqrt_pos.mpr hc
  field_simp [hRoot.ne', hS]
  rw [Real.sq_sqrt hc.le]
  ring

/-- If the normalizing integral is positive and finite, the normalized square-root
profile is admissible and attains the lower bound. -/
private theorem optimal_density_attains {a c : α → ℝ} {B : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hNormalizer : Integrable (fun x => √(a x * c x)) μ)
    (hS : 0 < normalizer μ a c) (hB : 0 < B) :
    let ρ := optimalDensity μ a c B
    (∀ᵐ x ∂μ, 0 ≤ ρ x) ∧
    (∀ᵐ x ∂μ, 0 < a x → 0 < ρ x) ∧
    Integrable (fun x => a x / ρ x) μ ∧
    Integrable (fun x => c x * ρ x) μ ∧
    (∫ x, c x * ρ x ∂μ) = B ∧
    (∫ x, a x / ρ x ∂μ) = normalizer μ a c ^ 2 / B := by
  let S := normalizer μ a c
  let ρ := optimalDensity μ a c B
  have hDensity : ∀ x, ρ x = B / S * √(a x / c x) := fun _ => rfl
  have hCost := cost_optimalDensity (B := B) ha hc hS.ne'
  have hObjective : (fun x => a x / ρ x) =ᵐ[μ] (fun x => S / B * √(a x * c x)) := by
    filter_upwards [ha, hc] with x ha hc
    by_cases hz : a x = 0
    · simp [hz]
    have ha' : 0 < a x := lt_of_le_of_ne ha (Ne.symm hz)
    have hRootA : 0 < √(a x) := Real.sqrt_pos.mpr ha'
    have hRootC : 0 < √(c x) := Real.sqrt_pos.mpr hc
    simp only [hDensity, Real.sqrt_div ha, Real.sqrt_mul ha]
    field_simp [hRootA.ne', hRootC.ne', hB.ne', hS.ne']
    nlinarith [Real.sq_sqrt ha]
  change (∀ᵐ x ∂μ, 0 ≤ ρ x) ∧ (∀ᵐ x ∂μ, 0 < a x → 0 < ρ x) ∧ _
  refine ⟨?_, ?_, (hNormalizer.const_mul (S / B)).congr hObjective.symm,
    (hNormalizer.const_mul (B / S)).congr hCost.symm, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (div_nonneg hB.le hS.le) (Real.sqrt_nonneg _)
  · filter_upwards [hc] with x hc ha
    exact mul_pos (div_pos hB hS) (Real.sqrt_pos.mpr (div_pos ha hc))
  · rw [integral_congr_ae hCost, integral_const_mul]
    change B / S * S = B
    field_simp [show S ≠ 0 from hS.ne']
  · rw [integral_congr_ae hObjective, integral_const_mul]
    change S / B * S = S ^ 2 / B
    ring

/-- An admissible density attains equality exactly when it agrees with the
normalized square-root profile almost everywhere. -/
private theorem reciprocal_integral_eq_iff {a c ρ : α → ℝ} {B : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hsupport : ∀ᵐ x ∂μ, 0 < a x → 0 < ρ x)
    (hObjective : Integrable (fun x => a x / ρ x) μ)
    (hCost : Integrable (fun x => c x * ρ x) μ)
    (hNormalizer : Integrable (fun x => √(a x * c x)) μ)
    (hS : 0 < normalizer μ a c) (hB : 0 < B) (hBudget : ∫ x, c x * ρ x ∂μ = B) :
    ((∫ x, a x / ρ x ∂μ) = normalizer μ a c ^ 2 / B) ↔
      ρ =ᵐ[μ] optimalDensity μ a c B := by
  constructor
  · intro hEquality
    let k := normalizer μ a c / B
    obtain ⟨hIntegrable, hGap⟩ :=
      reciprocal_integral_gap ha hc hρ hsupport hObjective hCost hNormalizer hB hBudget
    have hZero : (fun x => (√(a x / ρ x) - k * √(c x * ρ x)) ^ 2) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hIntegrable).mp
      rw [hGap, hEquality, sub_self]
    have hCross := sqrt_objective_mul_sqrt_cost (c := c) ha hρ hsupport
    have hOptimum := cost_optimalDensity (B := B) ha hc hS.ne'
    filter_upwards [hc, hρ, hZero, hCross, hOptimum] with x hc hρ hZero hCross hOptimum
    have hRoot : √(a x / ρ x) = k * √(c x * ρ x) := by
      change (√(a x / ρ x) - k * √(c x * ρ x)) ^ 2 = 0 at hZero
      apply sub_eq_zero.mp
      simpa using hZero
    have hScaled : k * (c x * ρ x) = √(a x * c x) := by
      calc
        k * (c x * ρ x) = k * (√(c x * ρ x) * √(c x * ρ x)) := by
          rw [← sq, Real.sq_sqrt (mul_nonneg hc.le hρ)]
        _ = _ := by rw [← mul_assoc, ← hRoot, hCross]
    apply mul_left_cancel₀ hc.ne'
    change c x * optimalDensity μ a c B x = B / normalizer μ a c * √(a x * c x) at hOptimum
    rw [hOptimum, ← hScaled]
    dsimp [k]
    field_simp [hB.ne', hS.ne']
  · intro hEqual
    calc
      _ = ∫ x, a x / optimalDensity μ a c B x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hEqual] with x hx
        rw [hx]
      _ = _ := (optimal_density_attains ha hc hNormalizer hS hB).2.2.2.2.2

end AnchorDensity

theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a c : α → ℝ) (B : ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hc : ∀ᵐ x ∂μ, 0 < c x)
    (hNormalizer : Integrable (fun x => √(a x * c x)) μ)
    (hS : 0 < ∫ x, √(a x * c x) ∂μ) (hB : 0 < B) :
    let S := ∫ x, √(a x * c x) ∂μ
    let ρ₀ : α → ℝ := fun x => B / S * √(a x / c x)
    let objective : (α → ℝ) → ℝ := fun ρ => ∫ x, a x / ρ x ∂μ
    let admissible : (α → ℝ) → Prop := fun ρ =>
      (∀ᵐ x ∂μ, 0 ≤ ρ x) ∧
      (∀ᵐ x ∂μ, 0 < a x → 0 < ρ x) ∧
      Integrable (fun x => a x / ρ x) μ ∧
      Integrable (fun x => c x * ρ x) μ ∧
      (∫ x, c x * ρ x ∂μ) = B
    admissible ρ₀ ∧ objective ρ₀ = S ^ 2 / B ∧
      ∀ ρ, admissible ρ → S ^ 2 / B ≤ objective ρ ∧
        (objective ρ = S ^ 2 / B ↔ ρ =ᵐ[μ] ρ₀) := by
  dsimp only
  obtain ⟨hρ₀, hSupport₀, hObjective₀, hCost₀, hBudget₀, hValue⟩ :=
    AnchorDensity.optimal_density_attains ha hc hNormalizer hS hB
  refine ⟨⟨hρ₀, hSupport₀, hObjective₀, hCost₀, hBudget₀⟩, hValue, ?_⟩
  rintro ρ ⟨hρ, hSupport, hObjective, hCost, hBudget⟩
  exact ⟨AnchorDensity.reciprocal_integral_lower_bound
      ha hc hρ hSupport hObjective hCost hNormalizer hB hBudget,
    AnchorDensity.reciprocal_integral_eq_iff
      ha hc hρ hSupport hObjective hCost hNormalizer hS hB hBudget⟩
