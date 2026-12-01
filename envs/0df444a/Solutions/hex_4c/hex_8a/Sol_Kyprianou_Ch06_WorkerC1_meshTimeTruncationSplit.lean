-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshTimeTruncationSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:01:38.219183+00:00
-- url     : https://prove2.me/submissions/8d549cbc-541d-45b9-ab8d-719941f60acf

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Theorems.hex_fe.hex_40.Thm_Kyprianou_Ch06_WorkerC1_tsumTruncationSplitV3
open Filter Topology
set_option autoImplicit false

theorem solution (D : Nat → Nat → Real) (c : Real) (n : Nat) (t : Nat)
    (hsumm : Summable (D n)) :
    (c * ∑' i, D n i) = (c * ∑' i, if i ≤ t then D n i else 0) + (c * ∑' i, if i ≤ t then (0:Real) else D n i) := by
  have h := Kyprianou.Ch06.WorkerC1.tsumTruncationSplitV3 (D n) c (fun i => i ≤ t) hsumm
  simpa using h
