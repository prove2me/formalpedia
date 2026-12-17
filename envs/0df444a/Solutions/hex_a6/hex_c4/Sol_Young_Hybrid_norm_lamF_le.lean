-- Prove2me | solution 1 for Young.Hybrid.norm_lamF_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:48.898881+00:00
-- url     : https://prove2.me/submissions/caa59f13-5e56-481b-8ba2-789fbfa9286c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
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
import Definitions.hex_15.hex_c1.Def_Young_Hybrid_SepPair
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Separating the pair coefficients (Theorem 1.5, stage E2)

When the pair character factors as `ξ(n) = \bar Φ₁(n) Φ₂(n)`, every coefficient of the pair kernel
separates: `ξ(m) \bar ξ(n) (m/n)^{i(t₂ - t₁)} = \bar λ_{Φ₁}(t₁)(m, n) · λ_{Φ₂}(t₂)(m, n)`
(`pcoef_eq_lamF`). This applies to the coefficients `pairCoef`, the Möbius coefficients `mobCoef`
(`mobCoef_eq_lamF`) and the expansion of the reciprocal Euler factors `H₀` (`hasSum_H0`).
-/

open Complex Finset
open scoped ComplexConjugate

namespace Young.Hybrid





















/-! ### The Möbius coefficients -/









/-! ### The expansion of `H₀` -/











end Young.Hybrid



open Complex Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

theorem solution {Φ : ℕ → ℂ} (hΦ : ∀ n, ‖Φ n‖ ≤ 1) (t : ℝ) (p : ℕ × ℕ) :
    ‖lamF Φ t p‖ ≤ 1 := by
  unfold lamF
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_one₀ (hΦ _) (norm_nonneg _) (hΦ _)
