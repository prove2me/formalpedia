-- Prove2me | solution 1 for IntegralResistanceCore.complete_graph_omega_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:59.920155+00:00
-- url     : https://prove2.me/submissions/964a77b4-be75-4ba6-896c-aa95598c1882

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (N : Nat) :
    2 * N ^ (N - 3) ∣ 2 * N ^ (N - 3) * (N - 1) := by
  exact Nat.dvd_mul_right _ _
