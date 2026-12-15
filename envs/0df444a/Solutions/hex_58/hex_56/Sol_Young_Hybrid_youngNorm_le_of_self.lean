-- Prove2me | solution 1 for Young.Hybrid.youngNorm_le_of_self
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:29.870956+00:00
-- url     : https://prove2.me/submissions/34d01bcf-d873-4b5e-a981-66f88ab5c832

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
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Theorems.hex_3f.hex_e1.Thm_Young_Hybrid_youngBound_youngNorm
import Theorems.hex_a0.hex_0f.Thm_Young_Hybrid_youngNorm_nonneg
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





theorem youngNorm_le (hD : 0 ≤ D) (h : YoungBound Θ Q k T N D) : youngNorm Θ Q k T N ≤ D :=
  csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hD, h⟩











end Young.Hybrid



open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

/-- If `youngSum Θ ≤ (Δ/2 + E) ‖α‖²` for all `α`, then `Δ ≤ 2E`. -/
theorem solution (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) {E : ℝ} (hE : 0 ≤ E)
    (hself : YoungBound Θ Q k T N (youngNorm Θ Q k T N / 2 + E)) :
    YoungBound Θ Q k T N (2 * E) := by
  have h0 := youngNorm_nonneg h
  have h1 := youngNorm_le (by positivity) hself
  exact youngBound_mono (youngBound_youngNorm h) (by linarith)
