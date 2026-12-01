-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshContactTimeTruncationSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:06:13.435533+00:00
-- url     : https://prove2.me/submissions/081a6718-683b-4126-a0c4-041944100cf8

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Theorems.hex_fe.hex_40.Thm_Kyprianou_Ch06_WorkerC1_tsumTruncationSplitV3
open Filter Topology
set_option autoImplicit false

theorem solution (D : Nat → Real) (T : Nat → WithTop NNReal) (c : Real) (t : NNReal)
    (hsumm : Summable D) [DecidablePred (fun i => T i ≤ (t : WithTop NNReal))] :
    (c * ∑' i, D i) = (c * ∑' i, if T i ≤ (t : WithTop NNReal) then D i else 0) + (c * ∑' i, if T i ≤ (t : WithTop NNReal) then (0:Real) else D i) := by
  have h := Kyprianou.Ch06.WorkerC1.tsumTruncationSplitV3 D c (fun i => T i ≤ (t : WithTop NNReal)) hsumm
  simpa using h
