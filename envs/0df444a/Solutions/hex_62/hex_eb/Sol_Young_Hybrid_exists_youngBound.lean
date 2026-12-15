-- Prove2me | solution 1 for Young.Hybrid.exists_youngBound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:49:14.206681+00:00
-- url     : https://prove2.me/submissions/692638c7-1e7e-420f-89bb-1cbeb6a646b8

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
import Theorems.hex_43.hex_b1.Thm_Young_Hybrid_trivial_bound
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

theorem solution (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N) :
    ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D := by
  refine ⟨_, ?_, trivial_bound hQ hk hT hN⟩
  have := Real.log_nonneg hN
  have := Real.log_nonneg hT
  positivity
