-- Prove2me | solution 2 for IntegralResistanceCore.complete_graph_omega_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:15:24.670707+00:00
-- url     : https://prove2.me/submissions/db2c9aa6-0e06-40d7-933c-2f82a79d450c

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (N : Nat) :
    2 * N ^ (N - 3) ∣ 2 * N ^ (N - 3) * (N - 1) :=
  Nat.dvd_mul_right _ _
