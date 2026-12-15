-- Prove2me | solution 1 for Young.Hybrid.integral_block_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:45:01.646692+00:00
-- url     : https://prove2.me/submissions/057cb2c2-f894-43ab-ad9b-3d66b93e085a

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
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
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



theorem norm_eitPair (c : ℝ) (x : ℕ × ℕ) : ‖eitPair c x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _



theorem norm_shiftCoeff (c : ℝ) (γ : ℕ × ℕ → ℂ) (x : ℕ × ℕ) : ‖shiftCoeff c γ x‖ = ‖γ x‖ := by
  rw [shiftCoeff, norm_mul, norm_eitPair, mul_one]

theorem lam_add {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t c : ℝ)
    (x : ℕ × ℕ) : lam χ θ (t + c) x = eitPair c x * lam χ θ t x := by
  unfold lam eitPair
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem lamΘ_add (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (t c : ℝ) (x : ℕ × ℕ) :
    lamΘ Θ χ θ (t + c) x = eitPair c x * lamΘ Θ χ θ t x := by
  classical
  unfold lamΘ
  split_ifs
  · exact lam_add χ θ t c x
  · simp

variable {Θ : ThetaSel}

/-- Translation in `t` moves into the coefficients. -/
theorem famG_add (Q : ℝ) (k : ℕ) (N : ℝ) (γ : ℕ × ℕ → ℂ) (t c : ℝ) :
    famG Θ Q k N γ (t + c) = famG Θ Q k N (shiftCoeff c γ) t := by
  unfold famG
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  congr 2
  refine sum_congr rfl fun x _ ↦ ?_
  rw [lamΘ_add, shiftCoeff]
  ring







end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- One block: `∫_{T'/2}^{T'} famG(t + c) dt ≤ D ‖γ‖²`. -/
theorem solution {Q : ℝ} {k : ℕ} {T' N D : ℝ} (hT' : 0 < T')
    (h : YoungBound Θ Q k T' N D) (γ : ℕ × ℕ → ℂ) (c : ℝ) :
    ∫ t in (T' / 2)..T', famG Θ Q k N γ (t + c) ≤ D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by
  have hc : Continuous (famG Θ Q k N (shiftCoeff c γ)) := continuous_famG Q k N _
  simp_rw [famG_add]
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hsub : Set.Ioc (T' / 2) T' ⊆ dyadic T' := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    show T' / 2 ≤ |t| ∧ |t| ≤ T'
    rw [abs_of_pos h0]
    exact ⟨ht.1.le, ht.2⟩
  have h1 : ∫ t in Set.Ioc (T' / 2) T', famG Θ Q k N (shiftCoeff c γ) t ≤
      ∫ t in dyadic T', famG Θ Q k N (shiftCoeff c γ) t :=
    setIntegral_mono_set (integrableOn_dyadic hc T')
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N _ t) hsub.eventuallyLE
  have h2 := h (shiftCoeff c γ)
  rw [youngSum_eq_famG] at h2
  simp_rw [norm_shiftCoeff] at h2
  exact h1.trans h2
