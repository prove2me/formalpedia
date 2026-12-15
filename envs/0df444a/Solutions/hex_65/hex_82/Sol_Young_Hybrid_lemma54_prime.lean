-- Prove2me | solution 1 for Young.Hybrid.lemma54_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:47:48.292367+00:00
-- url     : https://prove2.me/submissions/d590b1fd-0462-415f-aef3-9076ac942ef1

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
import Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
import Theorems.hex_11.hex_d0.Thm_Young_Hybrid_lemma54
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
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
variable {Θ : ThetaSel}

/-- **Young's Lemma 5.4**, `≪_ε` form: `S_γ ≤ C_ε M^ε Δ_Θ(Q, k, T, M) (‖γ⁽¹⁾‖² + ‖γ⁽²⁾‖²)`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {Q T M D : ℝ} {k : ℕ}, 0 ≤ D →
    YoungBound Θ Q k T M D → ∀ γ₁ γ₂ : ℕ × ℕ → ℂ,
      bilinSum Θ Q k T M γ₁ γ₂ ≤ C * M ^ ε * D *
        (∑ x ∈ pairs M, ‖γ₁ x‖ ^ 2 + ∑ x ∈ pairs M, ‖γ₂ x‖ ^ 2) := by
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow hε
  refine ⟨Cτ, by linarith, fun {Q T M D k} hD h γ₁ γ₂ ↦ (lemma54 h γ₁ γ₂).trans ?_⟩
  rw [← sum_add_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨ha, hb, hab⟩ := mem_pairs hx
  have hn : x.1 * x.2 ≠ 0 := by positivity
  have h1 := hτ _ hn
  have h2 : ((x.1 * x.2 : ℕ) : ℝ) ^ ε ≤ M ^ ε :=
    Real.rpow_le_rpow (by positivity) (by push_cast; exact hab) hε.le
  have h3 : 0 ≤ ‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2 := by positivity
  have hM : 0 ≤ M ^ ε := by
    have : (1 : ℝ) ≤ (x.1 * x.2 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    exact Real.rpow_nonneg (by push_cast at this ⊢; linarith) ε
  calc D / 2 * ((#(x.1 * x.2).divisors : ℝ) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2))
      ≤ D / 2 * ((Cτ * M ^ ε) * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2)) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ ≤ Cτ * M ^ ε * D * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by
        have : 0 ≤ Cτ * M ^ ε * D * (‖γ₁ x‖ ^ 2 + ‖γ₂ x‖ ^ 2) := by positivity
        nlinarith
