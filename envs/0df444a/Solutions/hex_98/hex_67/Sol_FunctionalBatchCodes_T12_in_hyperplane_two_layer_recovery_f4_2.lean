-- Prove2me | solution 2 for FunctionalBatchCodes.T12_in_hyperplane_two_layer_recovery_f4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:18:03.102658+00:00
-- url     : https://prove2.me/submissions/0354117d-280b-4068-a2ae-3b565fdc59fd

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution :
    ∀ alpha beta x y : Fin 4,
      alpha ≠ 0 → beta ≠ 0 → alpha ≠ beta →
      let ratio := f4Mul beta (f4Inv alpha)
      let sig_coord := x
      let sig_h := alpha
      let sig2_coord := f4Mul ratio y
      let sig2_h := beta
      f4Add (f4Mul ratio sig_coord) sig2_coord = f4Mul ratio (f4Add x y) ∧
      f4Add (f4Mul ratio sig_h) sig2_h = 0 := by
  decide
