-- Prove2me | solution 1 for Young.Hybrid.norm_e2Int_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:12.993997+00:00
-- url     : https://prove2.me/submissions/60124488-dced-4fc4-80ba-bacbc8799be3

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_54.hex_ab.Def_Young_Hybrid_E2Help
import Definitions.hex_d3.hex_4e.Def_Young_Hybrid_E2Int
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_a6.hex_fc.Def_Young_Hybrid_SepE2
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_26.hex_1d.Thm_Young_Hybrid_norm_dualFac0_one_sub_le
import Theorems.hex_be.hex_1a.Thm_Young_Hybrid_norm_mobCoef_le
import Theorems.hex_5f.hex_38.Thm_Young_Hybrid_norm_natCast_cpow_line_le
import Theorems.hex_62.hex_c4.Thm_Young_Hybrid_norm_pairCoef_le
import Theorems.hex_08.hex_3e.Thm_Young_Hybrid_xc_pos
import Mathlib

/-!
# Helpers for the shifted-line bilinear bound (Theorem 1.5, stage E2)

Bounds and continuity of the integrand `e2Int`, the side factors `a^{1-2s} ∏_{p | a} (1 - p^{2s-2})`
(`sideA`), `ζ(2 - 2s)` on the line, and the Fourier transform of the localized gamma factor.
-/

open Complex MeasureTheory Finset
open scoped FourierTransform ContDiff

namespace Young.Hybrid















/-! ### The integrand `e2Int` -/









end Young.Hybrid



open Complex MeasureTheory Finset
open scoped FourierTransform ContDiff
open Young
open Young.Hybrid

theorem solution {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {s₁ s₂ : Finset ℕ}
    (h₁ : s₁ ⊆ M.primeFactors) (h₂ : s₂ ⊆ M.primeFactors) (C : Finset CopPair) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u y, ‖e2Int q M hqM ξ u N' ε s₁ s₂ C y‖ ≤
      K * (‖gwM (lineS ε y)‖ * (1 + |y|) ^ 3) := by
  obtain ⟨Cd, hCd, hb⟩ := norm_dualFac0_one_sub_le (M := M) ξ hε hε2
  set Kd := Cd * N' ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1)
  refine ⟨1 / (2 * Real.pi) * Kd * C.card, by positivity, fun u y ↦ ?_⟩
  unfold e2Int
  have hS : ‖∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
      ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y))‖ ≤ C.card := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c ∈ C, ‖pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
          ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y))‖ ≤ ∑ c ∈ C, (1 : ℝ) := by
          refine sum_le_sum fun c _ ↦ ?_
          rw [norm_mul]
          exact mul_le_one₀ (norm_pairCoef_le _ _ _) (norm_nonneg _)
            (norm_natCast_cpow_line_le (xc_pos c) hε y)
      _ = C.card := by simp
  have hm := norm_mobCoef_le ξ u h₁ h₂
  have hd := hb u N' y hN
  have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hπ]
  have hy : 0 ≤ (1 + |y|) ^ 3 := by positivity
  calc 1 / (2 * Real.pi) * ‖gwM (lineS ε y)‖ *
        (‖dualFac0 q M ξ u N' (lineS ε y)‖ * ‖mobCoef ξ u s₁ s₂‖ * ‖_‖)
      ≤ 1 / (2 * Real.pi) * ‖gwM (lineS ε y)‖ * (Kd * (1 + |y|) ^ 3 * 1 * C.card) := by
        gcongr
    _ = _ := by ring
