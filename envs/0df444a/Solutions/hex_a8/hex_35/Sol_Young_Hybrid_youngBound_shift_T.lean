-- Prove2me | solution 1 for Young.Hybrid.youngBound_shift_T
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:47:26.424957+00:00
-- url     : https://prove2.me/submissions/9824840e-9127-4610-99bf-1d03c94ceb1a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_2b.hex_ed.Thm_Young_Hybrid_famG_nonneg
import Theorems.hex_84.hex_84.Thm_Young_Hybrid_integral_le_blocks
import Theorems.hex_1f.hex_55.Thm_Young_Hybrid_youngSum_eq_famG
import Mathlib

/-!
# Lemma T: shifting the height `t`

Translating `t ↦ t + c` multiplies `λ_{χθ,t}(a, b)` by the unimodular `(a/b)^{ic}`, which can be
moved into the coefficients (`famG_add`). Covering `T/2 ≤ |t| ≤ T` by `≤ 2(T/T' + 1)`
translates of `[T'/2, T']` gives

`youngBound_shift_T`: if `Δ_Θ(Q, k, T', N) ≤ D` and `0 < T' ≤ T`, then
`Δ_Θ(Q, k, T, N) ≤ 4 (T/T') D`.

The blueprint uses this to bound `X_eff Δ(R, ℓ, U, M)` with `X_eff < 1` (main-term section, bound
on `S⁽⁰⁾_{∞,2}`) and to move `|τ| ≤ 1` to height `≥ 1`.
-/

open Finset MeasureTheory

namespace Young.Hybrid













variable {Θ : ThetaSel}









end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Lemma T.** `Δ_Θ(Q, k, T, N) ≤ 4 (T/T') Δ_Θ(Q, k, T', N)` for `0 < T' ≤ T`. -/
theorem solution {Q : ℝ} {k : ℕ} {T T' N D : ℝ} (hT' : 0 < T') (hTT : T' ≤ T)
    (hD : 0 ≤ D) (h : YoungBound Θ Q k T' N D) : YoungBound Θ Q k T N (4 * (T / T') * D) := by
  intro γ
  have hT : 0 < T := hT'.trans_le hTT
  set F := famG Θ Q k N γ with hF
  have hFc : Continuous F := continuous_famG Q k N γ
  set A := D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := mul_nonneg hD (sum_nonneg fun _ _ ↦ by positivity)
  set J : ℕ := ⌈T / T'⌉₊ with hJ
  have hJle : (J : ℝ) ≤ T / T' + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hJcov : T / 2 ≤ J * (T' / 2) := by
    rw [show T / 2 = T / T' * (T' / 2) by field_simp]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  -- Split `dyadic T` into its two halves.
  have hsplit : ∫ t in dyadic T, F t ≤
      (∫ t in (-T)..(-T + T / 2), F t) + ∫ t in (T / 2)..(T / 2 + T / 2), F t := by
    have hsub : dyadic T ⊆ Set.Icc (-T) (-T / 2) ∪ Set.Icc (T / 2) T := by
      intro t ht
      replace ht : T / 2 ≤ |t| ∧ |t| ≤ T := ht
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; exact Or.inr ⟨ht.1, ht.2⟩
      · rw [abs_of_neg h0] at ht; exact Or.inl ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Icc (-T) (-T / 2)) (Set.Icc (T / 2) T) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      linarith [h1.2, h2.1]
    have e1 : ∫ t in Set.Icc (-T) (-T / 2) ∪ Set.Icc (T / 2) T, F t =
        (∫ t in Set.Icc (-T) (-T / 2), F t) + ∫ t in Set.Icc (T / 2) T, F t :=
      setIntegral_union hdisj measurableSet_Icc (hFc.integrableOn_Icc (μ := volume))
        (hFc.integrableOn_Icc (μ := volume))
    have hle := setIntegral_mono_set
      ((hFc.integrableOn_Icc (μ := volume)).union (hFc.integrableOn_Icc (μ := volume)))
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t) hsub.eventuallyLE
    rw [e1] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    congr 2 <;> ring_nf
  have hL := integral_le_blocks hT' h γ (-T) (T / 2) (by positivity) J hJcov
  have hR := integral_le_blocks hT' h γ (T / 2) (T / 2) (by positivity) J hJcov
  rw [youngSum_eq_famG]
  calc ∫ t in dyadic T, F t ≤ J * A + J * A := hsplit.trans (add_le_add hL hR)
    _ ≤ (T / T' + 1) * A + (T / T' + 1) * A := by gcongr
    _ ≤ 4 * (T / T') * A := by
        have : 1 ≤ T / T' := (one_le_div hT').2 hTT
        nlinarith
    _ = 4 * (T / T') * D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by rw [hA]; ring
