-- Prove2me | solution 2 for MetricGraphVertexZetaSharp.poisson_jensen_log_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:24:12.383317+00:00
-- url     : https://prove2.me/submissions/aa0108aa-2772-41f5-8405-f8fe3bea3862

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem solution (d : Nat) :
    (d * d) * (d - 1) = d * (d * (d - 1)) := by
  rw [Nat.mul_assoc]
