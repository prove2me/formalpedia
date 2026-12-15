-- Prove2me | solution 1 for Young.Hybrid.prodChar_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:21.317559+00:00
-- url     : https://prove2.me/submissions/08cb463c-89f3-44fb-83d4-8092804b8fe3

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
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
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_37.hex_b0.Thm_Young_Hybrid_prodChar_injective
import Mathlib

/-!
# Characters to coprime moduli

For `(q, p) = 1` every character mod `qp` is `χψ` for a unique pair `(χ mod q, ψ mod p)`
(`prodChar_bijective`). Young's Section 5.2 splits `ψ mod qk` this way into a part mod the
`k`-coprime part of `q` and a part mod the `k`-smooth part times `k`.
-/

open Finset

namespace Young.Hybrid

theorem card_dirichletCharacter (n : ℕ) [NeZero n] :
    Fintype.card (DirichletCharacter ℂ n) = n.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n







end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- For coprime levels, `(χ, ψ) ↦ χψ` is a bijection onto the characters mod `qp`. -/
theorem solution {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p) :
    Function.Bijective (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ p ↦
      prodChar y.1 y.2) := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have hinj : Function.Injective (fun y : DirichletCharacter ℂ q × DirichletCharacter ℂ p ↦
      prodChar y.1 y.2) := fun y y' h ↦ by
    obtain ⟨h1, h2⟩ := prodChar_injective hqp h
    exact Prod.ext h1 h2
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  rw [Fintype.card_prod, card_dirichletCharacter, card_dirichletCharacter,
    card_dirichletCharacter, Nat.totient_mul hqp]
