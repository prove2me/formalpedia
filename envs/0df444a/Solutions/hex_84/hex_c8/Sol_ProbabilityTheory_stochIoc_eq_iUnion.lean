-- Prove2me | solution 1 for ProbabilityTheory.stochIoc.eq_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:59.649126+00:00
-- url     : https://prove2.me/submissions/7fc67a12-6195-4d18-8ec9-26f3972212a2

import Batteries.Tactic.OpenPrivate
import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_5b.hex_7a.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F001
open private lt_coe_iff_le_coe_sub_one coe_lt_iff_coe_succ_le from Definitions.hex_5b.hex_7a.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F001

/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/

/-!
# Stochastic intervals

This file defines the **stochastic intervals** `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`,
`]]σ,τ[[` and the graph `[[σ]]` (blueprint `def:stochasticInterval`), and proves
that `]]σ,τ]]` is an `ElementaryPredictableSet` for bounded stopping times on `ℕ`
(blueprint `lem:elementaryPredictableSet_stochasticInterval`, issue
<https://github.com/RemyDegenne/brownian-motion/issues/440>).

For `σ, τ : Ω → T ∪ {∞}` (modelled as `Ω → WithTop ι`) over a time domain `ι`, a
stochastic interval is the subset of `ι × Ω` cut out by comparing the time
coordinate with `σ` and `τ`. Note these are subsets of `ι × Ω`, *not* of
`WithTop ι × Ω` — the time coordinate is a genuine time.

## Main definitions

* `stochIcc`, `stochIco`, `stochIoc`, `stochIoo` — the four
  stochastic intervals `[[σ,τ]]`, `[[σ,τ[[`, `]]σ,τ]]`, `]]σ,τ[[`.
* `stochGraph` — the graph `[[σ]] = {(t, ω) | t = σ ω}`.

## Main results

* `stochIoc.exists_elementaryPredictableSet` — for stopping times `σ, τ` with
  `τ` bounded by `n` on `ℕ`, the interval `]]σ,τ]]` is an `ElementaryPredictableSet`.
  It decomposes as the finite disjoint union `⋃_{i < n} (i, i+1] × {σ ≤ i < τ}`
  of predictable rectangles, which is exactly the data of an
  `ElementaryPredictableSet`. Only `τ` need be bounded (not `σ`).
-/


open MeasureTheory Set

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Stochastic intervals (general time domain) -/

section Defs
variable [Preorder ι]

end Defs

/-! ### `]]σ,τ]]` on `ℕ`: an elementary predictable set

The blueprint decomposition `]]σ,τ]] = ⋃ₖ (k-1, k] × {σ ≤ k-1 < τ}`. We index by
the *left* endpoint `i = k - 1`, so the building blocks are
`(i, i+1] × {σ ≤ i < τ}` for `i : ℕ`. -/

open ProbabilityTheory.stochIoc

variable {𝓕 : Filtration ℕ mΩ} {σ τ : Ω → ℕ∞}


theorem solution (σ τ : Ω → ℕ∞) :
    stochIoc σ τ = ⋃ i : ℕ, Set.Ioc i (i + 1) ×ˢ {ω | σ ω ≤ i ∧ i < τ ω} := by
  ext ⟨t, ω⟩
  simp only [mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlt, hle⟩
    obtain ⟨hsub, ht1⟩ := lt_coe_iff_le_coe_sub_one.mp hlt
    refine ⟨t - 1, ⟨by lia, by lia⟩, hsub, ?_⟩
    refine lt_of_lt_of_le ?_ hle
    refine coe_lt_iff_coe_succ_le.mpr ?_
    simp only [ht1, Nat.sub_add_cancel, ENat.some_eq_natCast]
    norm_cast
  · rintro ⟨i, ⟨hi_lt, hi_le⟩, hσi, hiτ⟩
    have ht : t = i + 1 := by lia
    subst ht
    exact ⟨lt_of_le_of_lt hσi (Nat.cast_lt.mpr (by lia)),
      (coe_lt_iff_coe_succ_le).mp hiτ⟩
-- TODO: turn `ElementaryPredictableSet` into a predicate?
