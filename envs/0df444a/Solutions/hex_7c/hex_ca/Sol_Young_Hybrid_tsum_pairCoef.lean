-- Prove2me | solution 1 for Young.Hybrid.tsum_pairCoef
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:29:33.3034+00:00
-- url     : https://prove2.me/submissions/0a5d0866-a46b-4d00-8b35-41b7116c437f

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The pair kernel and its Mellin form (Theorem 1.5, stage E)

For a Dirichlet character `χ` mod `M`, `u ∈ ℝ` and `N > 0`, the *pair kernel* is
`K_χ(u) = Σ_{m,n ≥ 1} w(mn/N) χ(m) \bar χ(n) (m/n)^{iu}`.
After opening the square in `S_∞`, each pair of family members contributes `K_ξ(t₂ - t₁)` with
`ξ = \bar ψ₁ ψ₂`. Mellin inversion gives (`pairKernel_mellin`)
`K_χ(u) = (1/2π) ∫ w̃(2 + it) N^{2+it} L(2 + it - iu, χ) L(2 + it + iu, χ⁻¹) dt`.
-/

open Complex MeasureTheory

namespace Young.Hybrid

/-- `Σ_{n ≥ 0} χ(n+1) (n+1)^{-w} = L(w, χ)` for `Re w > 1`. -/
theorem tsum_char_shift {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : 1 < w.re) :
    ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod M) * ((n + 1 : ℕ) : ℂ) ^ (-w) = χ.LFunction w := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hw, LSeries]
  have hs : LSeriesSummable (fun n ↦ χ n) w := χ.LSeriesSummable_of_one_lt_re hw
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs), LSeries.term_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpow_neg, div_eq_mul_inv]

theorem summable_norm_char_shift {M : ℕ} (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : 1 < w.re) :
    Summable fun n : ℕ ↦ ‖χ ((n + 1 : ℕ) : ZMod M) * ((n + 1 : ℕ) : ℂ) ^ (-w)‖ := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos n), neg_re]
  exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one χ _)











/-! ### Shifting to `Re s = -ε` off the diagonal -/





/-! ### The functional equation on `Re s = -ε` -/







end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- The double Dirichlet series of `pairCoef` is `L(s - iu, χ) L(s + iu, χ⁻¹)`. -/
theorem solution {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    ∑' i : ℕ × ℕ, pairCoef χ u i *
        (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) ^ (-s) =
      χ.LFunction (s - (u : ℂ) * I) * χ⁻¹.LFunction (s + (u : ℂ) * I) := by
  have h1 : 1 < (s - (u : ℂ) * I).re := by simpa using hs
  have h2 : 1 < (s + (u : ℂ) * I).re := by simpa using hs
  rw [← tsum_char_shift χ h1, ← tsum_char_shift χ⁻¹ h2,
    tsum_mul_tsum_of_summable_norm (summable_norm_char_shift χ h1)
      (summable_norm_char_shift χ⁻¹ h2)]
  refine tsum_congr fun i ↦ ?_
  have hm : ((i.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hn : ((i.2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have e : (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) =
      ((i.1 + 1 : ℕ) : ℂ) * ((i.2 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [e, natCast_mul_natCast_cpow]
  unfold pairCoef
  have c1 : ((i.1 + 1 : ℕ) : ℂ) ^ (-(s - (u : ℂ) * I)) =
      ((i.1 + 1 : ℕ) : ℂ) ^ ((u : ℂ) * I) * ((i.1 + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [← cpow_add _ _ hm]; ring_nf
  have c2 : ((i.2 + 1 : ℕ) : ℂ) ^ (-(s + (u : ℂ) * I)) =
      ((i.2 + 1 : ℕ) : ℂ) ^ (-((u : ℂ) * I)) * ((i.2 + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [← cpow_add _ _ hn]; ring_nf
  rw [c1, c2]
  ring
