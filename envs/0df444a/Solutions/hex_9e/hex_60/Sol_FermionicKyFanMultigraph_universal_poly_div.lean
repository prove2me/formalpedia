-- Prove2me | solution 1 for FermionicKyFanMultigraph.universal_poly_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:39:42.301418+00:00
-- url     : https://prove2.me/submissions/d1a8b864-235d-4aea-a363-951657e9d1ac

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r a lam : Int) :
    C_Q r a lam = 8 * (2 * lam - r * r + r) * P_S r a lam + (A_coeff r * lam + B_coeff r a) := by
  unfold C_Q P_S A_coeff B_coeff
  grind
