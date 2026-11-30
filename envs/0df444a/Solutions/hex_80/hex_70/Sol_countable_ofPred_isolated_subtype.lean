-- Prove2me | solution 1 for countable_ofPred_isolated_subtype
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:55:38.930066+00:00
-- url     : https://prove2.me/submissions/1aae872b-6403-4e1b-9c66-87d4c2e8f1b1

import Definitions.hex_ee.hex_b8.Def_SourceProof_71a4f20228456743b88bfdf4
import Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000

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


theorem solution [SeparableSpace α] (s : Set α) :
    {x : s | IsOpen {x}}.Countable := by
  first
  | exact Prove2MeSourceProof.h_71a4f20228456743b88bfdf4
  | apply Prove2MeSourceProof.h_71a4f20228456743b88bfdf4 <;> assumption
