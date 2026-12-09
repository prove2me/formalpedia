-- Prove2me | solution 1 for Z2LgtCmiV2.cert_dual2x2_hamiltonian_and_spearman_denominator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:11:32.481053+00:00
-- url     : https://prove2.me/submissions/bb821c03-7a0f-4050-80b8-453b7ec58c49

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution :
    checkDual2x2MatrixProps = true ∧
    factNat 8 = 40320 ∧
    10000 < factNat 8 := by
  decide
