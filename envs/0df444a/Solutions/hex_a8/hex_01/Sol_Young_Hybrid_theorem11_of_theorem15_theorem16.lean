-- Prove2me | solution 1 for Young.Hybrid.theorem11_of_theorem15_theorem16
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:56:17.591635+00:00
-- url     : https://prove2.me/submissions/6528e709-9c73-4d95-9c7a-10fe1d681dfd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_1c.hex_d7.Thm_Young_Hybrid_theorem11_of_theorem15_prime_theorem16_prime
import Theorems.hex_e4.hex_32.Thm_Young_Hybrid_theorem15_prime_of_theorem15
import Theorems.hex_7b.hex_d6.Thm_Young_Hybrid_theorem16_prime_of_theorem16
import Mathlib

/-!
# Young's Propositions 2.5 and 2.6

* `h1_of_h2` (Proposition 2.6): Theorem 1.6 and `H2(e)` give `H1(2 - 1/e)`.
* `h2_of_h1` (Proposition 2.5): Theorem 1.5 and `H1(e)` give `H2(2 - 1/e)`.

In each, the main case (`Q²kT ≥ N^{2-1/e}`, resp. `N ≥ (Q²kT)^{2-1/e}`) is the theorem with
`Δ̄'` bounded by Lemma 2.4 (resp. 2.3); the other case is reduced to it by pushing `Q`
(resp. `N`) up with Lemma 2.2 (resp. 2.1).
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}











/-! ### Proposition 2.6 -/







/-! ### Proposition 2.5 -/













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Young's Theorem 1.1 from Theorems 1.5 and 1.6** (the bootstrap of Section 2). -/
theorem solution (T15 : Theorem15) (T16 : Theorem16) : Theorem11 :=
  theorem11_of_theorem15_prime_theorem16_prime (theorem15_prime_of_theorem15 T15) (theorem16_prime_of_theorem16 T16)
