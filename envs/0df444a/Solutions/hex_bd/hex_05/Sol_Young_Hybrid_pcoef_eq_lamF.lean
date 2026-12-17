-- Prove2me | solution 1 for Young.Hybrid.pcoef_eq_lamF
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:45.600114+00:00
-- url     : https://prove2.me/submissions/85bb966f-f504-415a-8c5f-10b9f05edd30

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
import Theorems.hex_d8.hex_95.Thm_Young_Hybrid_inv_apply_eq_conj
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















theorem natCast_cpow_uI {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    (m : ℂ) ^ ((x : ℂ) * I) = Complex.exp ((x * Real.log m : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hm), ← natCast_log]; push_cast; ring_nf





/-! ### The Möbius coefficients -/









/-! ### The expansion of `H₀` -/











end Young.Hybrid



open Complex Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- **The pair coefficient separates.** -/
theorem solution {M : ℕ} {ξ : DirichletCharacter ℂ M} {Φ₁ Φ₂ : ℕ → ℂ}
    (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (t₁ t₂ : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    pcoef ξ (t₂ - t₁) (m, n) = conj (lamF Φ₁ t₁ (m, n)) * lamF Φ₂ t₂ (m, n) := by
  unfold pcoef lamF
  simp only
  rw [inv_apply_eq_conj, hξ, hξ, natCast_cpow_uI hm, ← neg_mul, ← ofReal_neg, natCast_cpow_uI hn]
  simp only [map_mul, Complex.conj_conj]
  rw [← Complex.exp_conj]
  have e1 : conj (((t₁ * (Real.log m - Real.log n) : ℝ) : ℂ) * I) =
      ((-(t₁ * (Real.log m - Real.log n)) : ℝ) : ℂ) * I := by
    rw [map_mul, conj_ofReal, conj_I]; push_cast; ring
  rw [e1]
  have e2 : Complex.exp (((t₂ - t₁) * Real.log m : ℝ) * I) *
      Complex.exp (((-(t₂ - t₁)) * Real.log n : ℝ) * I) =
      Complex.exp (((-(t₁ * (Real.log m - Real.log n))) : ℝ) * I) *
        Complex.exp (((t₂ * (Real.log m - Real.log n)) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (conj (Φ₁ m) * Φ₂ m * (Φ₁ n * conj (Φ₂ n))) * e2
