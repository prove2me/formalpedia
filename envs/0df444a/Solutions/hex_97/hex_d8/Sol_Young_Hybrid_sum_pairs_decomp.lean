-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_decomp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:39.326045+00:00
-- url     : https://prove2.me/submissions/39b2772c-bfdd-4710-9842-be55e8daa88d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Theorems.hex_39.hex_dc.Thm_Young_Hybrid_sum_pairs_conductor_eq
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

/-- **Pairs of characters mod `R`, by the conductor `r'` of `χ₁⁻¹χ₂`** (Lemma 4.9 for a general
kernel): `Σ_{χ₁, χ₂} H(χ₁, χ₂) = Σ_{r' ∣ R} pairAvg H r'`. -/
theorem solution {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) :
    ∑ χ₁, ∑ χ₂, H χ₁ χ₂ =
      ∑ r' ∈ R.divisors.attach, pairAvg H r' (Nat.dvd_of_mem_divisors r'.2) := by
  classical
  have hfib : ∀ χ₁ : DirichletCharacter ℂ R, ∑ χ₂, H χ₁ χ₂ =
      ∑ r' ∈ R.divisors, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r'), H χ₁ χ₂ := by
    intro χ₁
    rw [sum_fiberwise_of_maps_to (g := fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor)]
    intro χ₂ _
    exact Nat.mem_divisors.2 ⟨conductor_dvd_level _, NeZero.ne R⟩
  rw [sum_congr rfl fun χ₁ _ ↦ hfib χ₁, sum_comm, ← sum_attach]
  refine sum_congr rfl fun r' _ ↦ ?_
  have hr := Nat.dvd_of_mem_divisors r'.2
  haveI := neZero_of_dvd hr
  rw [sum_pairs_conductor_eq hr H, pairAvg]
