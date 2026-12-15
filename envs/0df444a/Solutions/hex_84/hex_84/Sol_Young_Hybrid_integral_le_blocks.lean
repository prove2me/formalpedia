-- Prove2me | solution 1 for Young.Hybrid.integral_le_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:16.690129+00:00
-- url     : https://prove2.me/submissions/06d78fcb-df43-48ae-9e8b-bfce146f41da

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
import Theorems.hex_8b.hex_bc.Thm_Young_Hybrid_integral_block_le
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

/-- Covering `[a, a + L]` by `J ≥ 2L/T'` blocks of length `T'/2`. -/
theorem solution {Q : ℝ} {k : ℕ} {T' N D : ℝ} (hT' : 0 < T')
    (h : YoungBound Θ Q k T' N D) (γ : ℕ × ℕ → ℂ) (a L : ℝ) (hL : 0 ≤ L) (J : ℕ)
    (hJ : L ≤ J * (T' / 2)) :
    ∫ t in a..a + L, famG Θ Q k N γ t ≤ J * (D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2) := by
  set F := famG Θ Q k N γ with hF
  have hFc : Continuous F := continuous_famG Q k N γ
  set s := T' / 2 with hs
  have hs0 : 0 < s := by positivity
  have h1 : ∫ t in a..a + L, F t ≤ ∫ t in a..a + J * s, F t :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t)
      (hFc.intervalIntegrable _ _)
  have h2 : ∫ t in a..a + J * s, F t =
      ∑ j ∈ range J, ∫ t in (a + j * s)..(a + (j + 1) * s), F t := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
      (a := fun j : ℕ ↦ a + j * s) (n := J) fun j _ ↦ hFc.intervalIntegrable _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]
  have h3 : ∀ j : ℕ, ∫ t in (a + j * s)..(a + (j + 1) * s), F t =
      ∫ t in (T' / 2)..T', F (t + (a + (j - 1) * s)) := by
    intro j
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> rw [hs] <;> ring
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ j ∈ range J, ∫ t in (a + j * s)..(a + (j + 1) * s), F t
      ≤ ∑ _j ∈ range J, D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 :=
        sum_le_sum fun j _ ↦ by rw [h3]; exact integral_block_le hT' h γ _
    _ = J * (D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2) := by rw [sum_const, card_range, nsmul_eq_mul]
