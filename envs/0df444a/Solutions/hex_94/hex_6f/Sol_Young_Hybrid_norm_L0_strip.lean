-- Prove2me | solution 1 for Young.Hybrid.norm_L0_strip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:22:29.758115+00:00
-- url     : https://prove2.me/submissions/2f80fec2-1a25-4411-8aab-ce683d7740d6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_b9.hex_4d.Thm_Young_Hybrid_LFunctionTrivChar_growth
import Mathlib

/-!
# Shifting the dual weight past `s = 1/2` (Theorem 1.5, stage E)

The dual weight `∫_{(-ε)} w̃(s) D(s) x^{s-1}` is moved to `Re s = 1 - ε`. The only pole crossed
is that of `L(2 - 2s, χ₀)` at `s = 1/2`, and since `R(1/2, u) = 1` and `γ_{1/2}(u) = 1` its residue
is `w̃(1/2) (N/x)^{1/2} ∏_{p | M} (1 - 1/p) / 2`: exactly the elementary main term (`dual_shift`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid





















end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- `L(2 - 2s, χ₀)` on the strip, away from the real axis. -/
theorem solution (M : ℕ) [NeZero M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
      ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖ ≤ C * (1 + |s.im|) ^ 2 := by
  obtain ⟨C, hC, hCb⟩ := LFunctionTrivChar_growth M
  refine ⟨C * 26, by positivity, fun s h1 h2 h3 ↦ ?_⟩
  set w : ℂ := 2 * (1 - s)
  have hre : -1 / 2 ≤ w.re := by simp [w]; linarith
  have hwim : w.im = -2 * s.im := by simp [w]
  have hne : w ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; rw [hwim] at this; simp at this; rw [this] at h3; simp at h3
    linarith
  have hn : ‖w‖ ≤ 4 * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im w
    have hr : |w.re| ≤ 3 := by
      simp only [w]; rw [abs_le]; simp; constructor <;> linarith
    rw [hwim, abs_mul] at this; norm_num at this
    linarith
  have hinv : ‖w - 1‖⁻¹ ≤ 1 := by
    have : 1 ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      rw [sub_im, hwim, one_im, sub_zero, abs_mul] at this; norm_num at this
      linarith
    exact inv_le_one_of_one_le₀ this
  refine (hCb w hre hne).trans ?_
  have hy : 0 ≤ |s.im| := abs_nonneg _
  have : (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ ≤ 26 * (1 + |s.im|) ^ 2 := by
    have h0 : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith
  calc C * ((1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹) ≤ C * (26 * (1 + |s.im|) ^ 2) :=
        mul_le_mul_of_nonneg_left this hC
    _ = C * 26 * (1 + |s.im|) ^ 2 := by ring
