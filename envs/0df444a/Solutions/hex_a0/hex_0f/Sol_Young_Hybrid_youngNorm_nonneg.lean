-- Prove2me | solution 1 for Young.Hybrid.youngNorm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:23.119981+00:00
-- url     : https://prove2.me/submissions/865ccd1d-6dd9-448c-8bbd-3ffda13b208e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The norm `Δ(Q, k, T, N)` as a number

`youngNorm Θ Q k T N` is the least `D ≥ 0` with `YoungBound Θ Q k T N D`. It exists for
`Q, T, N ≥ 1`, `k ≥ 1` by the trivial bound, and is attained (`youngBound_youngNorm`). The
monotonicity lemmas of Young's Section 2 compare `Δ` with itself, so they need it as a number.
-/

open Finset

namespace Young.Hybrid

variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

















end Young.Hybrid



open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

theorem solution (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) : 0 ≤ youngNorm Θ Q k T N :=
  le_csInf h fun _ hx ↦ hx.1
