-- Prove2me | solution 1 for Young.Hybrid.sum_char_split3
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:42:00.15852+00:00
-- url     : https://prove2.me/submissions/6e641285-145b-4824-ba66-506f1ed0585b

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
import Theorems.hex_89.hex_8c.Thm_Young_Hybrid_sum_prodChar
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

/-- CRT splitting of the characters mod `a X`, `X = (P M) R`. -/
theorem solution {a P R : ℕ} (ha : a ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0)
    (h1 : Nat.Coprime a (P * R)) (h2 : Nat.Coprime P R) {β : Type*} [AddCommMonoid β]
    (G : DirichletCharacter ℂ (a * (P * R)) → β) :
    ∑ χ, G χ = ∑ χ' : DirichletCharacter ℂ a, ∑ ζ : DirichletCharacter ℂ P,
      ∑ ν : DirichletCharacter ℂ R, G (prodChar χ' (prodChar ζ ν)) := by
  haveI : NeZero a := ⟨ha⟩
  haveI : NeZero P := ⟨hP⟩
  haveI : NeZero R := ⟨hR⟩
  haveI : NeZero (P * R) := ⟨mul_ne_zero hP hR⟩
  rw [sum_prodChar h1]
  refine sum_congr rfl fun χ' _ ↦ ?_
  rw [sum_prodChar h2]
