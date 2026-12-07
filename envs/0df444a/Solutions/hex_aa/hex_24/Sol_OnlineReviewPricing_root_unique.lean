-- Prove2me | solution 1 for OnlineReviewPricing.root_unique
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T13:57:17.456612+00:00
-- url     : https://prove2.me/submissions/d8428aa8-518c-4ff8-832b-ee1dd657b0b9

import Mathlib
import Definitions.hex_39.hex_e2.Def_OnlineReviewPricing_rootFunction
import Definitions.hex_81.hex_a7.Def_OnlineReviewPricing_IsRootOf14

open OnlineReviewPricing

theorem solution (μ μ₀ γ T : ℝ) (hγ : 0 < γ) (hT : 0 < T)
    (h15 : γ * T * (μ - μ₀) / (4 * (1 + γ * T)) < 1) :
    StrictMono (rootFunction μ μ₀ γ T) ∧ Function.Surjective (rootFunction μ μ₀ γ T) ∧
      ∃! z, IsRootOf14 μ μ₀ γ T z := by
  set a := γ * T with ha_def
  have ha : 0 < a := mul_pos hγ hT
  have hc : a * (μ - μ₀) < 4 * (1 + a) := by
    rwa [div_lt_one (by positivity)] at h15
  have hD : ∀ z, 0 < (1 + a) * Real.exp z + 1 := fun z => by positivity
  have hform : rootFunction μ μ₀ γ T = fun z => z + Real.exp z - μ + 1 -
      (μ₀ - μ) * ((1 + Real.exp z) / ((1 + a) * Real.exp z + 1)) := by
    funext z
    have hE := Real.exp_pos z
    have h1 : γ * ell z * T + 1 = ((1 + a) * Real.exp z + 1) / (1 + Real.exp z) := by
      unfold ell; rw [ha_def]; field_simp; ring
    unfold rootFunction
    rw [h1, div_div_eq_mul_div, mul_div_assoc]
  have hderiv : ∀ z, HasDerivAt (rootFunction μ μ₀ γ T)
      (1 + Real.exp z + (μ₀ - μ) * (a * Real.exp z / ((1 + a) * Real.exp z + 1) ^ 2)) z := by
    intro z
    rw [hform]
    show HasDerivAt ((fun x => ((id : ℝ → ℝ) + Real.exp) x - μ + 1) -
      fun y => (μ₀ - μ) * ((1 + Real.exp y) / ((1 + a) * Real.exp y + 1))) _ z
    have hq : HasDerivAt (fun z => (1 + Real.exp z) / ((1 + a) * Real.exp z + 1))
        ((Real.exp z * ((1 + a) * Real.exp z + 1) - (1 + Real.exp z) * ((1 + a) * Real.exp z))
          / ((1 + a) * Real.exp z + 1) ^ 2) z := by
      have h1 : HasDerivAt (fun z => 1 + Real.exp z) (Real.exp z) z := by
        simpa using (Real.hasDerivAt_exp z).const_add 1
      have h2 : HasDerivAt (fun z => (1 + a) * Real.exp z + 1) ((1 + a) * Real.exp z) z := by
        simpa using ((Real.hasDerivAt_exp z).const_mul (1 + a)).add_const 1
      exact h1.div h2 (hD z).ne'
    have := ((((hasDerivAt_id z).add (Real.hasDerivAt_exp z)).sub_const μ).add_const 1).sub
      (hq.const_mul (μ₀ - μ))
    refine this.congr_deriv ?_
    rw [← sub_eq_zero]
    have := (hD z).ne'
    field_simp
    ring
  have hcont : Continuous (rootFunction μ μ₀ γ T) :=
    continuous_iff_continuousAt.2 fun z => (hderiv z).continuousAt
  have hmono : StrictMono (rootFunction μ μ₀ γ T) := by
    apply strictMono_of_deriv_pos
    intro z
    rw [(hderiv z).deriv]
    have hE := Real.exp_pos z
    have hDz := hD z
    set E := Real.exp z
    set D := (1 + a) * E + 1
    have hD2 : 0 < D ^ 2 := by positivity
    have hamgm : 4 * (1 + a) * E ≤ D ^ 2 := by
      have : 0 ≤ ((1 + a) * E - 1) ^ 2 := sq_nonneg _
      nlinarith
    have key : 0 < (1 + E) * D ^ 2 + (μ₀ - μ) * (a * E) := by
      nlinarith [mul_pos hE hD2, mul_lt_mul_of_pos_right hc hE]
    have : 1 + E + (μ₀ - μ) * (a * E / D ^ 2) =
        ((1 + E) * D ^ 2 + (μ₀ - μ) * (a * E)) / D ^ 2 := by
      field_simp
    rw [this]; positivity
  have hsurj : Function.Surjective (rootFunction μ μ₀ γ T) := by
    intro y
    set K := |μ₀ - μ| + |μ| + 1
    have hfrac : ∀ z, |(μ₀ - μ) * ((1 + Real.exp z) / ((1 + a) * Real.exp z + 1))| ≤ |μ₀ - μ| := by
      intro z
      have hE := Real.exp_pos z
      have h0 : 0 ≤ (1 + Real.exp z) / ((1 + a) * Real.exp z + 1) := by positivity
      have h1 : (1 + Real.exp z) / ((1 + a) * Real.exp z + 1) ≤ 1 := by
        rw [div_le_one (hD z)]; nlinarith
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
    have hup : ∀ z, rootFunction μ μ₀ γ T z ≤ z + Real.exp z + K := by
      intro z; rw [hform]; dsimp only
      have := neg_abs_le ((μ₀ - μ) * ((1 + Real.exp z) / ((1 + a) * Real.exp z + 1)))
      have := hfrac z; have := neg_abs_le μ; have := abs_nonneg (μ₀ - μ)
      linarith
    have hlo : ∀ z, z + Real.exp z - K ≤ rootFunction μ μ₀ γ T z := by
      intro z; rw [hform]; dsimp only
      have := le_abs_self ((μ₀ - μ) * ((1 + Real.exp z) / ((1 + a) * Real.exp z + 1)))
      have := hfrac z; have := le_abs_self μ
      linarith
    have hK : 0 < K := by positivity
    set z1 := min 0 (y - K - 1)
    set z2 := y + K
    have h12 : z1 ≤ z2 := by
      have := min_le_right 0 (y - K - 1); linarith
    have hg1 : rootFunction μ μ₀ γ T z1 ≤ y := by
      have := hup z1
      have hz0 : z1 ≤ 0 := min_le_left _ _
      have : Real.exp z1 ≤ 1 := Real.exp_le_one_iff.2 hz0
      have := min_le_right 0 (y - K - 1)
      linarith
    have hg2 : y ≤ rootFunction μ μ₀ γ T z2 := by
      have := hlo z2; have := Real.exp_pos z2; linarith
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc h12 hcont.continuousOn ⟨hg1, hg2⟩
    exact ⟨z, hz⟩
  have hiff : ∀ z, IsRootOf14 μ μ₀ γ T z ↔ rootFunction μ μ₀ γ T z = 0 := by
    intro z; unfold IsRootOf14 rootFunction; constructor <;> intro h <;> linarith
  refine ⟨hmono, hsurj, ?_⟩
  obtain ⟨z, hz⟩ := hsurj 0
  refine ⟨z, (hiff z).2 hz, fun w hw => hmono.injective ?_⟩
  rw [(hiff w).1 hw, hz]
