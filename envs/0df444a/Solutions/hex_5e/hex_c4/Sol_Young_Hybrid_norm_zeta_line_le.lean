-- Prove2me | solution 1 for Young.Hybrid.norm_zeta_line_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:18:24.446667+00:00
-- url     : https://prove2.me/submissions/139accd4-5c48-4d3f-9df5-7cd86d05cfd8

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
import Theorems.hex_62.hex_d5.Thm_Young_Hybrid_LFunctionTrivChar_line_ne_one
import Theorems.hex_4f.hex_90.Thm_Young_Hybrid_zeta_growth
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

theorem solution {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖riemannZeta (2 * (1 - lineS ε y))‖ ≤ C * (1 + |y|) ^ 2 := by
  obtain ⟨Cz, hCz, hz⟩ := zeta_growth
  set K := 4 + (1 - 2 * ε)⁻¹ with hK
  have hinv0 : 0 < (1 - 2 * ε)⁻¹ := by
    have : 0 < 1 - 2 * ε := by linarith
    positivity
  have hK4 : 4 ≤ K := by simp only [hK]; linarith
  have hKi : (1 - 2 * ε)⁻¹ ≤ K := by simp only [hK]; linarith
  refine ⟨(Cz + 1) * (25 * K), by positivity, fun y ↦ ?_⟩
  set w := 2 * (1 - lineS ε y) with hw
  have hwre : w.re = 2 * ε := by simp [w, lineS]
  have hwim : w.im = -2 * y := by simp [w, lineS]
  refine (hz w (by rw [hwre]; linarith) (LFunctionTrivChar_line_ne_one hε2 y)).trans ?_
  have hn : ‖w‖ ≤ 1 + 2 * |y| := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [hwre, hwim, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hε]
    linarith
  have hinv : ‖w - 1‖⁻¹ ≤ (1 - 2 * ε)⁻¹ := by
    have : 1 - 2 * ε ≤ ‖w - 1‖ := by
      have := Complex.abs_re_le_norm (w - 1)
      rw [sub_re, hwre, one_re, abs_of_neg (by linarith)] at this
      linarith
    exact inv_anti₀ (by linarith) this
  have hy : 0 ≤ |y| := abs_nonneg _
  have hy1 : 1 ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith)
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have a : (1 + ‖w‖) ^ 2 ≤ 4 * (1 + |y|) ^ 2 := by nlinarith
  have b : (1 - 2 * ε)⁻¹ ≤ K * (1 + |y|) ^ 2 := by nlinarith
  have c : 4 * (1 + |y|) ^ 2 ≤ K * (1 + |y|) ^ 2 := by nlinarith
  calc Cz * (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ ≤ Cz * (K * (1 + |y|) ^ 2) + K * (1 + |y|) ^ 2 := by
        gcongr <;> linarith
    _ ≤ (Cz + 1) * (25 * K) * (1 + |y|) ^ 2 := by
        have : 0 ≤ K * (1 + |y|) ^ 2 := by positivity
        nlinarith
