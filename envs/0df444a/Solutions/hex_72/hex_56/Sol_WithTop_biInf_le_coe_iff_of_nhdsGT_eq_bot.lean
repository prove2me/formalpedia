-- Prove2me | solution 1 for WithTop.biInf_le_coe_iff_of_nhdsGT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:21:11.274196+00:00
-- url     : https://prove2.me/submissions/49965763-a7ac-4cb1-a17a-39d4a93ed495

import Definitions.hex_39.hex_47.Def_SourceProof_e70760bb16da1487d7b5170e
import Mathlib.Probability.Process.Stopping



open MeasureTheory

open Filter Topology in

theorem solution {ι κ : Type*}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι] {s : Set κ}
    {x : κ → WithTop ι} {i : ι} (hi : 𝓝[>] i = ⊥) :
    ⨅ n ∈ s, x n ≤ i ↔ ∃ n ∈ s, x n ≤ i := by
  first
  | exact Prove2MeSourceProof.h_e70760bb16da1487d7b5170e
  | apply Prove2MeSourceProof.h_e70760bb16da1487d7b5170e <;> assumption
