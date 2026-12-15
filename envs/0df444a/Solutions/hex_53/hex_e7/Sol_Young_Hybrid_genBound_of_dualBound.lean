-- Prove2me | solution 1 for Young.Hybrid.genBound_of_dualBound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:28.554897+00:00
-- url     : https://prove2.me/submissions/39942a78-000b-4895-ba5c-663a9ad08289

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
import Theorems.hex_be.hex_94.Thm_Young_Hybrid_sum_mul_dualVec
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



theorem fam_nonneg {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (h : ∀ q χ θ, 0 ≤ f q χ θ) : 0 ≤ fam Qs k f := by
  unfold fam
  exact sum_nonneg fun q _ ↦ sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ h q χ θ















end fam











variable {k : ℕ}



theorem continuous_primalSum (N : ℝ) (α : ℕ × ℕ → ℂ) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) : Continuous (primalSum N α Λ q χ θ) := by
  unfold primalSum
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (hΛ q χ θ x)





theorem genSum_nonneg (Qs : Finset ℕ) (T N : ℝ) (Λ : Kern k) (α : ℕ × ℕ → ℂ) :
    0 ≤ genSum Qs k T N Λ α :=
  fam_nonneg fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)















/-- `2|uv| ≤ c|u|² + |v|²/c`. -/
theorem two_mul_le_amgm {c u v : ℝ} (hc : 0 < c) : 2 * (u * v) ≤ c * u ^ 2 + v ^ 2 / c := by
  have : 0 ≤ (c * u - v) ^ 2 / c := by positivity
  have e : (c * u - v) ^ 2 / c = c * u ^ 2 + v ^ 2 / c - 2 * (u * v) := by
    field_simp; ring
  linarith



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

/-- **Duality, dual ⇒ primal.** -/
theorem solution (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (hD : 0 ≤ D)
    (h : DualBound Qs k T N Λ D) : GenBound Qs k T N Λ D := by
  intro α
  set β : Coef k := fun q χ θ t ↦ (starRingEnd ℂ) (primalSum N α Λ q χ θ t)
  have hβ : ∀ q χ θ, Continuous (β q χ θ) := fun q χ θ ↦
    Complex.continuous_conj.comp (continuous_primalSum N α hΛ q χ θ)
  set B := dualVec Qs k T Λ β
  have hYc : ∑ x ∈ pairs N, α x * B x = ((genSum Qs k T N Λ α : ℝ) : ℂ) := by
    rw [sum_mul_dualVec Qs T N hΛ α β hβ]
    unfold genSum fam
    push_cast
    refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [β]
    rw [Complex.conj_mul']
    push_cast; rfl
  have hβn : betaNormSq Qs k T β = genSum Qs k T N Λ α := by
    unfold betaNormSq genSum; simp only [β, Complex.norm_conj]
  have hY0 := genSum_nonneg Qs T N Λ α
  refine le_of_amgm hY0 (sum_nonneg fun _ _ ↦ sq_nonneg _) hD fun c hc ↦ ?_
  have hB := h β hβ
  rw [hβn] at hB
  have h1 : 2 * genSum Qs k T N Λ α ≤ ∑ x ∈ pairs N, 2 * (‖α x‖ * ‖B x‖) := by
    have := norm_sum_le (pairs N) (fun x ↦ α x * B x)
    rw [hYc, Complex.norm_real, Real.norm_of_nonneg hY0] at this
    rw [← mul_sum]; simp only [norm_mul] at this; linarith
  have h2 : ∑ x ∈ pairs N, 2 * (‖α x‖ * ‖B x‖) ≤
      c * ∑ x ∈ pairs N, ‖α x‖ ^ 2 + (∑ x ∈ pairs N, ‖B x‖ ^ 2) / c := by
    rw [mul_sum, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ two_mul_le_amgm hc
  have h3 : (∑ x ∈ pairs N, ‖B x‖ ^ 2) / c ≤ D * genSum Qs k T N Λ α / c :=
    div_le_div_of_nonneg_right hB hc.le
  linarith
