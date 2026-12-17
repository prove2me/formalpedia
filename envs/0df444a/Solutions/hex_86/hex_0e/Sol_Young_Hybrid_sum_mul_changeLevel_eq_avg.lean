-- Prove2me | solution 1 for Young.Hybrid.sum_mul_changeLevel_eq_avg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:47.186878+00:00
-- url     : https://prove2.me/submissions/efdf015f-c554-4ac2-8e38-bd4c8904f357

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

/-!
# Pairs of characters with a given conductor of the quotient (Theorem 1.5, stage C)

Lemma 4.6, Corollary 4.7 and Lemma 4.9 of the paper. Write `G_q` for the characters mod `q`, and
for `r ∣ q` view `G_r ⊆ G_q` through `changeLevel`.

Instead of a transversal of `G_q / G_r`, we average over all `γ ∈ G_q` with weight `1/|G_r|`;
each pair `(χ₁, χ₂)` with `χ₁⁻¹ χ₂ ∈ G_r` arises from exactly `|G_r|` triples `(γ, ψ₁, ψ₂)`.

* `sum_pairs_factorsThrough_eq` (Lemma 4.6):
  `Σ_{χ₁⁻¹χ₂ ∈ G_r} F(χ₁, χ₂) = |G_r|⁻¹ Σ_{γ ∈ G_q} Σ_{ψ₁, ψ₂ ∈ G_r} F(γψ₁, γψ₂)`.
* `sum_pairs_conductor_eq` (Corollary 4.7): with `cond(χ₁⁻¹χ₂) = r` the right side gets the
  factor `Σ_u c_r(u) ψ₁⁻¹(u) ψ₂(u)`, which separates `ψ₁` from `ψ₂`.
* `normSq_sum_char_eq` (Lemma 4.9, (4.14)):
  `|Σ_θ b_θ|² = Σ_{k' ∣ k} |G_{k'}|⁻¹ Σ_{δ ∈ G_k} Σ_u c_{k'}(u) (Σ_{θ'} b_{δθ'} θ'(u)) conj(…)`.
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid

variable {q r : ℕ} [NeZero q] [NeZero r]





















end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q r : ℕ} [NeZero q] [NeZero r]

/-- Averaging over `γ`: `Σ_{χ₁} Σ_ψ F(χ₁, χ₁ψ) = |G_r|⁻¹ Σ_γ Σ_{ψ₁, ψ₂} F(γψ₁, γψ₂)`. -/
theorem solution (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
          F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by
  have hc : (Fintype.card (DirichletCharacter ℂ r) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  conv_rhs => rw [sum_comm]
  have key : ∀ ψ₁ : DirichletCharacter ℂ r,
      ∑ γ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ r,
        F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) =
      ∑ χ₁, ∑ ψ : DirichletCharacter ℂ r, F χ₁ (χ₁ * changeLevel hr ψ) := by
    intro ψ₁
    rw [← Equiv.sum_comp (Equiv.mulRight (changeLevel hr ψ₁)⁻¹)]
    refine sum_congr rfl fun χ₁ _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft ψ₁)]
    refine sum_congr rfl fun ψ _ ↦ ?_
    simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, map_mul]
    congr 1 <;> group
  rw [sum_congr rfl fun ψ₁ _ ↦ key ψ₁, sum_const, card_univ, nsmul_eq_mul]
