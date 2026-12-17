-- Prove2me | solution 1 for Young.Hybrid.pairAvg_eq_X
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:57.148489+00:00
-- url     : https://prove2.me/submissions/f2f386b3-8891-4062-a203-085af75a702c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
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

theorem solution {R : ℕ} [NeZero R]
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) {r' : ℕ} (hr : r' ∣ R) :
    haveI := neZero_of_dvd hr
    pairAvg H r' hr = pairAvgX fun γ ψ₁ ψ₂ ↦ H (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) :=
  rfl
