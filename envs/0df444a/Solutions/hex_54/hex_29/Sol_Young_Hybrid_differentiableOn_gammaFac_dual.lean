-- Prove2me | solution 1 for Young.Hybrid.differentiableOn_gammaFac_dual
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:01.976197+00:00
-- url     : https://prove2.me/submissions/ec8c2cb6-001a-4cb8-a213-68e34a6d3d1f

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
import Theorems.hex_ad.hex_aa.Thm_Young_Hybrid_hasDerivAt_GammaR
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

theorem solution (u : ℝ) :
    DifferentiableOn ℂ (fun s ↦ gammaFac (1 - s) u) lowerHP := by
  intro s hs
  have hs' : s.re < 1 := hs
  have e : (fun s ↦ gammaFac (1 - s) u) = fun s ↦
      Complex.Gammaℝ (1 - s + (u : ℂ) * I) * Complex.Gammaℝ (1 - s - (u : ℂ) * I) *
        ((Complex.Gammaℝ (1 - (1 - s) + (u : ℂ) * I))⁻¹ *
          (Complex.Gammaℝ (1 - (1 - s) - (u : ℂ) * I))⁻¹) := by
    ext s; unfold gammaFac; rw [div_eq_mul_inv, mul_inv]
  rw [e]
  have g1 : DifferentiableAt ℂ (fun s ↦ Complex.Gammaℝ (1 - s + (u : ℂ) * I)) s :=
    (hasDerivAt_GammaR (by simp; linarith)).differentiableAt.comp s (by fun_prop)
  have g2 : DifferentiableAt ℂ (fun s ↦ Complex.Gammaℝ (1 - s - (u : ℂ) * I)) s :=
    (hasDerivAt_GammaR (by simp; linarith)).differentiableAt.comp s (by fun_prop)
  have hi := Complex.differentiable_Gammaℝ_inv
  exact ((g1.mul g2).mul (((hi _).comp s (by fun_prop)).mul ((hi _).comp s (by fun_prop))))
    |>.differentiableWithinAt
