-- Prove2me | solution 1 for Young.Hybrid.coprime_outer_R_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:01:42.945383+00:00
-- url     : https://prove2.me/submissions/f8e9a1b1-5aa7-4ee3-8e1e-8b5f8fe9d656

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_62.hex_ef.Thm_Young_Hybrid_coprime_iff_factorization
import Theorems.hex_aa.hex_33.Thm_Young_Hybrid_fac_qM
import Theorems.hex_cc.hex_8c.Thm_Young_Hybrid_fac_qP
import Theorems.hex_d3.hex_a9.Thm_Young_Hybrid_fac_qR
import Theorems.hex_b7.hex_cc.Thm_Young_Hybrid_qM_ne_zero
import Theorems.hex_be.hex_30.Thm_Young_Hybrid_qP_ne_zero
import Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
import Mathlib

/-!
# Lemma 4.11: re-indexing pairs of characters of varying moduli (Theorem 1.5, stage C)

For moduli `q₁, q₂` with outer tuple `o = (q₁⁺, q₁⁻, q₂⁺, q₂⁻, R)` (Definition 4.10, `QSplit`)
we have `qᵢ = aᵢ Xᵢ` with `X₁ = (q₁⁺q₁⁻) R`. A character mod `q₁` splits (CRT) as
`χ₁' ζ₁ ν₁` with `χ₁'` mod `a₁`, `ζ₁` mod `q₁⁺q₁⁻` and `ν₁` mod `R`. The pair `(ν₁, ν₂)` of
characters mod `R` is then decomposed by the conductor `r'` of `ν₁⁻¹ν₂` (`pairAvgD`), and so is the
pair `(θ₁, θ₂)` of characters mod `k`.

`sum_pairs_lemma411` is the resulting identity for an arbitrary kernel `F`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid















end Young.Hybrid



open Finset DirichletCharacter
open Young
open Young.Hybrid

theorem solution (q₁ q₂ : ℕ) : Nat.Coprime (qP q₂ q₁ * qM q₂ q₁) (qR q₁ q₂) := by
  rw [coprime_iff_factorization (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)]
  intro p
  rw [Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _), Finsupp.add_apply, fac_qP, fac_qM,
    fac_qR]
  split_ifs <;> omega
