-- Prove2me | solution 3 for Z2LgtCmiV2.cert_dual2x2_hamiltonian_and_spearman_denominator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:17:26.052897+00:00
-- url     : https://prove2.me/submissions/b96f0cae-6163-43d3-a9df-e1476562423f

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    checkDual2x2MatrixProps = true ∧
    factNat 8 = 40320 ∧
    10000 < factNat 8 := by
  first | rfl | decide
