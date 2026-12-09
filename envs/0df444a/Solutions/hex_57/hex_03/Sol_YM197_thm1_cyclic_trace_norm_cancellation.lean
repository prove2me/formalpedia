-- Prove2me | solution 1 for YM197.thm1_cyclic_trace_norm_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:56:51.535432+00:00
-- url     : https://prove2.me/submissions/353bcf6b-ddcf-41c3-aa91-fefc41fc767e

import Theorems.hex_51.hex_70.Thm_YM197_add_comm_z
import Theorems.hex_9d.hex_a3.Thm_YM197_succ_mul_z

open YM197

theorem solution (q k : Nat) :
    k + q * k = (q + 1) * k :=
  Eq.trans (add_comm_z k (q * k)) (Eq.symm (succ_mul_z q k))
