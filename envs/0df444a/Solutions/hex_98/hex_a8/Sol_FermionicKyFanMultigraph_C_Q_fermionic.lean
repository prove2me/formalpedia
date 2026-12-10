-- Prove2me | solution 1 for FermionicKyFanMultigraph.C_Q_fermionic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:40:10.431914+00:00
-- url     : https://prove2.me/submissions/2f68f100-c8d6-452b-a87c-6f63cd5ebb68

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (a lam : Int) :
    C_Q 2 a lam = 8 * (4 * lam * lam * lam - 8 * a * lam * lam - (24 * a - 3) * lam + (18 * a - 9)) := by
  unfold C_Q
  grind
