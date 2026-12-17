-- Prove2me | solution 1 for Young.Hybrid.norm_H0_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:44:17.044903+00:00
-- url     : https://prove2.me/submissions/d01b443b-4f3c-4742-8d5a-cc74e482730a

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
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
import Theorems.hex_46.hex_2b.Thm_Young_Hybrid_norm_eulerFac_ge
import Mathlib

/-!
# The tail of the dual sum (Theorem 1.5, stage E)

Moving the numerator-free dual weight `∫_{(-ε)} w̃(s) D₀(s) x^{s-1}` far to the left, to
`Re s = -A`, crosses no poles and shows
`|W(x)| ≪_A 4^{ω(M)} N^{-A} q^{1+2A} (1 + |u|)^{1+2A} x^{-1-A}` (`dual_tail0`):
the dual sum may be truncated at `x ≍ q² (1 + |u|)² / N` up to a power saving.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid













end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u : ℝ) {s : ℂ}
    (hs : s.re ≤ 0) : ‖H0 M χs u s‖ ≤ 4 ^ #M.primeFactors := by
  unfold H0
  rw [norm_inv, norm_mul]
  have b1 := norm_eulerFac_ge M χs (w := 1 - s - (u : ℂ) * I) (by simp; linarith)
  have b2 := norm_eulerFac_ge M χs⁻¹ (w := 1 - s + (u : ℂ) * I) (by simp; linarith)
  have hp : (0 : ℝ) < (1 / 2) ^ #M.primeFactors * (1 / 2) ^ #M.primeFactors := by positivity
  calc (‖eulerFac M χs (1 - s - (u : ℂ) * I)‖ * ‖eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I)‖)⁻¹
      ≤ ((1 / 2 : ℝ) ^ #M.primeFactors * (1 / 2) ^ #M.primeFactors)⁻¹ :=
        inv_anti₀ hp (mul_le_mul b1 b2 (by positivity) (norm_nonneg _))
    _ = 4 ^ #M.primeFactors := by
        rw [← mul_pow, ← inv_pow]; norm_num
