-- Prove2me | solution 1 for Young.Hybrid.norm_bilin_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:14.773363+00:00
-- url     : https://prove2.me/submissions/c4d9e209-34f9-4b0b-bc77-af155a2d5931

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_f6.hex_0b.Thm_Young_Hybrid_bilin_eq
import Theorems.hex_c1.hex_d7.Thm_Young_Hybrid_divCoeff_conj
import Mathlib

/-!
# Young's Lemma 5.4: removing the coprimality `(a₁b₁, a₂b₂) = 1`

For coefficients `γ⁽¹⁾, γ⁽²⁾` on the pairs of size `M`, Young's Lemma 5.4 bounds

`S_γ = ∫ ∑_q ∑*_χ ∑_θ |∑_{(a₁b₁, a₂b₂) = 1} γ⁽¹⁾_{a₁,b₁} γ⁽²⁾_{a₂,b₂} λ_{χθ,t}(a₁, b₁) \bar{λ_{χθ,t}(a₂, b₂)}| dt`

by `Δ(Q, k, T, M)` times the norms of the `γ⁽ⁱ⁾`. Young's proof: detect `(a₁b₁, a₂b₂) = 1` by
Möbius inversion, so the sum factors as `∑_e μ(e) A₁(e) \bar{A₂(e)}`, and use
`|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`. We use a single Möbius variable `e ∣ (a₁b₁, a₂b₂)` (Young uses four);
the loss is the divisor function, which the divisor bound makes `≪ M^ε`.

`lemma54`: `S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)` when `Δ_Θ(Q, k, T, M) ≤ D`,
for every selection `Θ`. We use the dyadic range `T/2 ≤ |t| ≤ T` of our norms (Young prints
`[-T, T]` here, a harmless mismatch: cover `[-T, T]` dyadically).
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid



















variable {Θ : ThetaSel}









end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid

/-- The pointwise bound `|∑_e μ(e) A₁ \bar A₂| ≤ ∑_e (|A₁|² + |A₂|²)/2`. -/
theorem solution (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) :
    ‖bilin M γ₁ γ₂ L‖ ≤ ∑ e ∈ range (⌊M⌋₊ + 1),
      (‖∑ x ∈ pairs M, divCoeff e γ₁ x * L x‖ ^ 2 +
        ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ ^ 2) / 2 := by
  rw [bilin_eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ ↦ ?_)
  set A := ∑ x ∈ pairs M, divCoeff e γ₁ x * L x
  have hB : ‖∑ y ∈ pairs M, divCoeff e γ₂ y * (starRingEnd ℂ) (L y)‖ =
      ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_mul, Complex.conj_conj, divCoeff_conj]
  have hμ : ‖(μ e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  rw [norm_mul, norm_mul, hB]
  set u := ‖A‖
  set v := ‖∑ x ∈ pairs M, divCoeff e (fun y ↦ (starRingEnd ℂ) (γ₂ y)) x * L x‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have h2 : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
  calc ‖(μ e : ℂ)‖ * (u * v) ≤ 1 * (u * v) :=
        mul_le_mul_of_nonneg_right hμ (mul_nonneg hu hv)
    _ ≤ _ := by rw [one_mul]; exact h2
