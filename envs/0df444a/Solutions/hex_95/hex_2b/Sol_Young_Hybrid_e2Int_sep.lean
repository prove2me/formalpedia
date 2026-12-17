-- Prove2me | solution 1 for Young.Hybrid.e2Int_sep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:11.195919+00:00
-- url     : https://prove2.me/submissions/8e188754-22c5-485c-8fb6-6570e5cf97f5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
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
import Definitions.hex_67.hex_68.Def_Young_Hybrid_E2Fam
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
import Definitions.hex_f9.hex_77.Def_Young_Hybrid_SepCore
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
import Theorems.hex_2a.hex_ea.Thm_Young_Hybrid_e2_integrand_sep
import Theorems.hex_1b.hex_5e.Thm_Young_Hybrid_lineS_re
import Mathlib

/-!
# The shifted-line term of a family of pairs (Theorem 1.5, stage E2)

For a family of pairs `(j₁, j₂)` whose pair characters factor as `\bar Φ₁(j₁) Φ₂(j₂)`, with moduli
`q = a(j₁) b(j₂) q₀` and levels whose primes are those of `a(j₁)`, `b(j₂)` and `M₀`, the
shifted-line term `φ((t₂ - t₁)/T') e2Line` satisfies a bilinear bound through the large-sieve
bounds of the two sides (`e2_family_bound`).
-/

open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff

namespace Young.Hybrid






















/-! ### Side factors -/

















end Young.Hybrid



open Complex MeasureTheory Finset
open scoped ComplexConjugate FourierTransform ContDiff
open Young
open Young.Hybrid

/-- **The separated form of `e2Int`** with the side factors split off; the common primes of `a`
and `b` are counted twice through `eulX (gcd a b)`. -/
theorem solution {q M L₀ : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {ξ : DirichletCharacter ℂ q}
    {Φ₁ Φ₂ : ℕ → ℂ} (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (hE : EulerSupp M L₀ ξ)
    {s₁ s₂ : Finset ℕ} (h₁ : s₁ ⊆ L₀.primeFactors) (h₂ : s₂ ⊆ L₀.primeFactors) (N' : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {a b q₀ M₀ : ℕ} (hq : q = a * b * q₀)
    (hMpf : M.primeFactors = a.primeFactors ∪ (b.primeFactors ∪ M₀.primeFactors))
    (ha : a ≠ 0) (hb : b ≠ 0) (hd₁ : Disjoint a.primeFactors M₀.primeFactors)
    (hd₂ : Disjoint b.primeFactors M₀.primeFactors) (C : Finset CopPair) (t₁ t₂ y : ℝ) :
    e2Int q M hqM ξ (t₂ - t₁) N' ε s₁ s₂ C y * eulX (Nat.gcd a b) ε y =
      zFac N' ε q₀ M₀ (s₁.card + s₂.card) y * (sideA a ε y * sideA b ε y) *
        gammaFac (1 - lineS ε y) (t₂ - t₁) *
        (∑' d, eD (lineS ε y) d * (conj (rhoD Φ₁ (primeProd s₁) (primeProd s₂) (L := L₀) d t₁) *
          rhoD Φ₂ (primeProd s₁) (primeProd s₂) d t₂)) *
        ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
          ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c) := by
  have hs : (lineS ε y).re < 1 := by rw [lineS_re]; linarith
  have hsep := e2_integrand_sep hqM hξ hE h₁ h₂ N' hs C t₁ t₂
  unfold e2Int
  rw [hsep]
  have hw : 2 * (1 - lineS ε y) ≠ 1 := LFunctionTrivChar_line_ne_one hε2 y
  have key : (∏ p ∈ a.primeFactors ∪ (b.primeFactors ∪ M₀.primeFactors),
        (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))) *
      ∏ p ∈ (Nat.gcd a b).primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y)))) =
      (∏ p ∈ M₀.primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))) *
        ((∏ p ∈ a.primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))) *
          ∏ p ∈ b.primeFactors, (1 - (p : ℂ) ^ (-(2 * (1 - lineS ε y))))) := by
    rw [← union_assoc, prod_union (disjoint_union_left.2 ⟨hd₁, hd₂⟩), Nat.primeFactors_gcd ha hb,
      ← prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)]
    ring
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw, hMpf, hq, Nat.cast_mul,
    natCast_mul_natCast_cpow, Nat.cast_mul, natCast_mul_natCast_cpow]
  unfold zFac sideA eulX
  linear_combination (1 / (2 * Real.pi) * gwM (lineS ε y) * (N' : ℂ) ^ lineS ε y *
    (a : ℂ) ^ (1 - 2 * lineS ε y) * (b : ℂ) ^ (1 - 2 * lineS ε y) *
    (q₀ : ℂ) ^ (1 - 2 * lineS ε y) * riemannZeta (2 * (1 - lineS ε y)) *
    (-1) ^ (s₁.card + s₂.card) * gammaFac (1 - lineS ε y) (t₂ - t₁) *
    (∑' d, eD (lineS ε y) d * (conj (rhoD Φ₁ (primeProd s₁) (primeProd s₂) (L := L₀) d t₁) *
      rhoD Φ₂ (primeProd s₁) (primeProd s₂) d t₂)) *
    ∑ c ∈ C.filter (fun c ↦ Nat.Coprime (xc c) L₀),
      ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y)) * (conj (lamC Φ₁ t₁ c) * lamC Φ₂ t₂ c)) * key
