-- Prove2me | solution 1 for Young.Hybrid.sum_prodChar
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:36.084325+00:00
-- url     : https://prove2.me/submissions/43deb30e-c8bc-4c2d-bd31-4f8d6d47cc6d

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
import Theorems.hex_5f.hex_a6.Thm_Young_Hybrid_prodChar_bijective
import Mathlib

/-!
# Characters to coprime moduli

For `(q, p) = 1` every character mod `qp` is `χψ` for a unique pair `(χ mod q, ψ mod p)`
(`prodChar_bijective`). Young's Section 5.2 splits `ψ mod qk` this way into a part mod the
`k`-coprime part of `q` and a part mod the `k`-smooth part times `k`.
-/

open Finset

namespace Young.Hybrid









end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- Sums over characters mod `qp` split as double sums. -/
theorem solution {q p : ℕ} [NeZero q] [NeZero p] (hqp : Nat.Coprime q p) {β : Type*}
    [AddCommMonoid β] (F : DirichletCharacter ℂ (q * p) → β) :
    ∑ φ, F φ = ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ p, F (prodChar χ ψ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ (prodChar_bijective hqp) _ _ fun _ ↦ rfl).symm
