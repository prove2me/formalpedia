-- Prove2me | solution 1 for countable_ofPred_isolated_within
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:29:57.919132+00:00
-- url     : https://prove2.me/submissions/ef3e4c25-7a01-4aa8-84e0-afe0f6c7b4db

import Theorems.hex_80.hex_70.Thm_countable_ofPred_isolated_subtype
import Mathlib.Topology.Order.T5

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# Hereditary separability of linear orders

In this file we prove some results about a separable linearly ordered topological space.

## Main results

* `exists_isOpen_ordConnected_mem_subset`: every point of an open set has an open order connected
  neighbourhood contained in that set.
* `isTopologicalBasis_isOpen_ordConnected`: the open order connected sets form a topological basis.
* `countable_ofPred_isolated_subtype`: in a separable linearly ordered topological space, the
  points of a subset that are isolated in the subspace topology form a countable set.
* `countable_ofPred_isolated_within`: the same statement for the points `x ∈ s` with
  `𝓝[s \ {x}] x = ⊥`, as a set in `α`.
* `Set.separableSpace`: a separable linearly ordered topological space is hereditarily separable.

## TODO

Define the class of GO-spaces and generalize the hereditary separability result.

-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

section OrdConnected

end OrdConnected


theorem solution [SeparableSpace α] {s : Set α} :
    {x ∈ s | 𝓝[s \ {x}] x = ⊥}.Countable := by
  refine ((countable_ofPred_isolated_subtype s).image Subtype.val).mono ?_
  rintro x ⟨hxs, hx⟩
  refine ⟨⟨x, hxs⟩, ?_, rfl⟩
  rwa [mem_ofPred_eq, isOpen_singleton_iff_punctured_nhds, nhds_ne_subtype_eq_bot_iff,
    ← nhdsWithin_inter', ← sdiff_eq_compl_inter]
