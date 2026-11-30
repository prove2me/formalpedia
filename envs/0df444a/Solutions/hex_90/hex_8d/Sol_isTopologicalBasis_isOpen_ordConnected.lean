-- Prove2me | solution 1 for isTopologicalBasis_isOpen_ordConnected
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:31:03.292658+00:00
-- url     : https://prove2.me/submissions/1736b186-05ac-4719-8aa1-3212b9969d26

import Theorems.hex_97.hex_ce.Thm_exists_isOpen_ordConnected_mem_subset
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


theorem solution :
    IsTopologicalBasis {V : Set α | IsOpen V ∧ V.OrdConnected} :=
  isTopologicalBasis_of_isOpen_of_nhds (fun _ hu ↦ hu.1) fun _ _ ha hu ↦
    let ⟨V, hVo, hVc, haV, hVu⟩ := exists_isOpen_ordConnected_mem_subset hu ha
    ⟨V, ⟨hVo, hVc⟩, haV, hVu⟩
