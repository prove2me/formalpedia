-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.poisson_jensen_log_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:22:53.713831+00:00
-- url     : https://prove2.me/submissions/20a8a30b-dfa1-49d3-abe8-7816572b0955

import Mathlib
import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp
theorem solution (d : Nat) :
    (d * d) * (d - 1) = d * (d * (d - 1)) := by rw [Nat.mul_assoc]
