-- Prove2me | solution 1 for Young.Hybrid.pairAvgX_congr
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:07.007215+00:00
-- url     : https://prove2.me/submissions/c3f5291b-edbb-4a03-8427-72416190cd62

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Theorems.hex_7a.hex_36.Thm_Young_Hybrid_sum_cPrim_mul
import Mathlib

/-!
# Bounding the conductor averages of Lemma 4.9 (Theorem 1.5, stage E2)

`pairAvg H r' = |G_{r'}|⁻¹ Σ_γ Σ_u c(u) Σ_{ψ₁, ψ₂} \bar ψ₁(u) ψ₂(u) H(γψ₁, γψ₂)`.
`norm_pairAvg_le`: if every twisted bilinear form `Σ_{ψ₁, ψ₂} \bar w₁(ψ₁) w₂(ψ₂) H(γψ₁, γψ₂)` with
`|wᵢ| ≤ 1` is at most `B (Σ_{ψ₁} n₁(γψ₁)²)^{1/2} (Σ_{ψ₂} n₂(γψ₂)²)^{1/2}`, then
`|pairAvg H r'| ≤ (Σ_u |c(u)|) B (Σ_ν n₁(ν)²)^{1/2} (Σ_ν n₂(ν)²)^{1/2}` (Cauchy–Schwarz over `γ`).
(`sum_norm_cPrim_le`: `Σ_u |c(u)| ≤ τ(r')`.)
-/

open Finset DirichletCharacter
open scoped ComplexConjugate

namespace Young.Hybrid















end Young.Hybrid



open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- Only the pairs with `ψ̄₁ψ₂` primitive count. -/
theorem solution {R r' : ℕ} [NeZero r']
    {H H' : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ}
    (h : ∀ γ ψ₁ ψ₂, (ψ₁⁻¹ * ψ₂).IsPrimitive → H γ ψ₁ ψ₂ = H' γ ψ₁ ψ₂) :
    pairAvgX H = pairAvgX H' := by
  classical
  have key : ∀ (K : DirichletCharacter ℂ R → DirichletCharacter ℂ r' → DirichletCharacter ℂ r' → ℂ)
      (γ : DirichletCharacter ℂ R), ∑ u : (ZMod r')ˣ, cPrim r' u *
        ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r', ψ₁⁻¹ u * ψ₂ u * K γ ψ₁ ψ₂ =
      ∑ ψ₁ : DirichletCharacter ℂ r', ∑ ψ₂ : DirichletCharacter ℂ r',
        (if (ψ₁⁻¹ * ψ₂).IsPrimitive then 1 else 0) * K γ ψ₁ ψ₂ := by
    intro K γ
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ψ₁ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun ψ₂ _ ↦ ?_
    rw [← sum_cPrim_mul, sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [MulChar.mul_apply]; ring
  unfold pairAvgX
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [key, key]
  refine sum_congr rfl fun ψ₁ _ ↦ sum_congr rfl fun ψ₂ _ ↦ ?_
  split_ifs with hp
  · rw [h γ ψ₁ ψ₂ hp]
  · simp
