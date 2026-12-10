-- Prove2me | solution 1 for FermionicKyFanMultigraph.universal_resultant_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:39:58.927532+00:00
-- url     : https://prove2.me/submissions/04b93e65-8c48-4a7a-9333-4c70929e02ba

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem solution (r a : Int) :
    let b_S := r * (r * a - 1)
    let D_S := b_S * b_S + 8 * a * r * r * r * r
    A_coeff r * A_coeff r * D_S
      - (A_coeff r * b_S + 4 * B_coeff r a) * (A_coeff r * b_S + 4 * B_coeff r a)
    = 32 * (r * r * r * r) * (r * r * r * r) * (r - 1) * (r - 1)
        * (a * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1)) := by
  unfold A_coeff B_coeff
  grind
