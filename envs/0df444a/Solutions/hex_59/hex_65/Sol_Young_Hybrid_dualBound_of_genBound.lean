-- Prove2me | solution 1 for Young.Hybrid.dualBound_of_genBound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:27.882317+00:00
-- url     : https://prove2.me/submissions/e4327d10-690a-4acd-91f6-1b774a53bba5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_a4.hex_fb.Thm_Young_Hybrid_betaNormSq_nonneg
import Theorems.hex_be.hex_94.Thm_Young_Hybrid_sum_mul_dualVec
import Theorems.hex_d6.hex_c5.Thm_Young_Hybrid_two_norm_fam_le
import Mathlib

/-!
# Duality for Young's quadratic form

`Δ(Q, k, T, N)` is also the norm of the dual form (Young's (1.4)):
`∑_{(a,b)} |∑_{q,χ,θ} ∫ β_{q,χ,θ}(t) λ_{χθ,t}(a,b) dt|² ≤ Δ ∑_{q,χ,θ} ∫ |β_{q,χ,θ}|²`.
We take `β` continuous in `t`, which is enough for both directions
(`dualBound_of_youngBound`, `youngBound_of_dualBound`).
-/

open Finset MeasureTheory

namespace Young.Hybrid



section fam

variable {Qs : Finset ℕ} {k : ℕ}



















end fam











variable {k : ℕ}



theorem continuous_primalSum (N : ℝ) (α : ℕ × ℕ → ℂ) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) : Continuous (primalSum N α Λ q χ θ) := by
  unfold primalSum
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (hΛ q χ θ x)

























/-- From `2X ≤ cA + D X / c` for all `c > 0` (with `X, A ≥ 0`), conclude `X ≤ D A`. -/
theorem le_of_amgm {X A D : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ c > 0, 2 * X ≤ c * A + D * X / c) : X ≤ D * A := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := ε / (A + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 := h (D + δ) (by positivity)
  have h2 : D * X / (D + δ) ≤ X := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : δ * A ≤ ε := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ}
variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}

/-- **Duality, primal ⇒ dual.** -/
theorem solution (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (hD : 0 ≤ D)
    (h : GenBound Qs k T N Λ D) : DualBound Qs k T N Λ D := by
  intro β hβ
  set B := dualVec Qs k T Λ β
  set α : ℕ × ℕ → ℂ := fun x ↦ (starRingEnd ℂ) (B x)
  have hX : ∑ x ∈ pairs N, α x * B x = ((∑ x ∈ pairs N, ‖B x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun x _ ↦ by simp only [α]; rw [Complex.conj_mul']
  have hαn : ∑ x ∈ pairs N, ‖α x‖ ^ 2 = ∑ x ∈ pairs N, ‖B x‖ ^ 2 := by
    simp only [α, Complex.norm_conj]
  refine le_of_amgm (sum_nonneg fun _ _ ↦ sq_nonneg _) (betaNormSq_nonneg _ _ _) hD
    fun c hc ↦ ?_
  have key := two_norm_fam_le Qs T β (primalSum N α Λ) hβ
    (continuous_primalSum N α hΛ) hc
  rw [← sum_mul_dualVec Qs T N hΛ α β hβ, hX, Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg fun _ _ ↦ sq_nonneg _)] at key
  have hY := h α
  rw [hαn] at hY
  have : genSum Qs k T N Λ α / c ≤ (D * ∑ x ∈ pairs N, ‖B x‖ ^ 2) / c :=
    div_le_div_of_nonneg_right hY hc.le
  unfold betaNormSq
  unfold genSum at this
  linarith
