-- Prove2me | solution 1 for Young.Hybrid.norm_gammaFac_strip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:20:01.57279+00:00
-- url     : https://prove2.me/submissions/81b2cfce-1f48-4be2-b7e6-247c1e9a71f7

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
import Theorems.hex_5b.hex_25.Thm_Young_Hybrid_norm_gammaFac_le
import Theorems.hex_fe.hex_e0.Thm_Young_Hybrid_norm_gammaFac_le_large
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

/-- `γ_{1-s}(u)` on the strip `ε ≤ Re (1 - s) ≤ 3/2`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) (u : ℝ), -1 / 2 ≤ s.re → s.re ≤ 1 - ε →
      ‖gammaFac (1 - s) u‖ ≤ C * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := norm_gammaFac_le_large (A := 3 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, h₂⟩ := norm_gammaFac_le hε hε2
  refine ⟨C₁ + C₂, by positivity, fun s u h1 h2 ↦ ?_⟩
  have e : 1 - s = ((1 - s.re : ℝ) : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e]
  have hy : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hu : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hP : 1 ≤ (1 + |s.im|) * (1 + |u|) := by nlinarith
  rcases le_total (1 / 2) (1 - s.re) with h | h
  · have := h₁ (1 - s.re) (-s.im) u h (by linarith)
    rw [abs_neg] at this
    refine this.trans ?_
    have h3 : ((1 + |s.im|) * (1 + |u|)) ^ (2 * (1 - s.re) - 1) ≤ ((1 + |s.im|) * (1 + |u|)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    rw [Real.rpow_two] at h3
    calc C₁ * ((1 + |s.im|) * (1 + |u|)) ^ (2 * (1 - s.re) - 1)
        ≤ C₁ * ((1 + |s.im|) * (1 + |u|)) ^ 2 := mul_le_mul_of_nonneg_left h3 hC₁
      _ ≤ (C₁ + C₂) * ((1 + |s.im|) * (1 + |u|)) ^ 2 := by
          gcongr; linarith
      _ = _ := by ring
  · have := h₂ (1 - s.re) (-s.im) u (by linarith) h
    rw [abs_neg] at this
    refine this.trans ?_
    have h3 : (1 + |u|) ^ (2 * (1 - s.re) - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)
    calc C₂ * (1 + |s.im|) * (1 + |u|) ^ (2 * (1 - s.re) - 1) ≤ C₂ * (1 + |s.im|) * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ (C₁ + C₂) * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2 := by
          have : 1 + |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith
          have : 1 ≤ (1 + |u|) ^ 2 := one_le_pow₀ hu
          calc C₂ * (1 + |s.im|) * 1 ≤ (C₁ + C₂) * 1 * (1 + |s.im|) ^ 2 := by
                rw [mul_one, mul_one]; gcongr; linarith
            _ ≤ _ := by gcongr
