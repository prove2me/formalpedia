-- Prove2me | solution 1 for BornRigidity.d2_trine_and_sic_2design_zeros
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:37:34.859923+00:00
-- url     : https://prove2.me/submissions/1d55a112-ac7e-4afb-8132-d477e6e6edd7

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution :
    let trineQ := legendreSeq (qNorm (-1) 2) 6
    let g4Trine := qMul (qNorm 4 3) (qAdd (qOfNat 1) (qMul (qOfNat 2) (listGetQ trineQ 4)))
    let g2Sic3 := qAdd (qOfNat 1) (qMul (qOfNat 8) (listGetQ (qSeqDim3 (qNorm 1 4) 2) 2))
    let g2Sic4 := qAdd (qOfNat 1) (qMul (qOfNat 15) (listGetQ (qSeqDim4 (qNorm 1 5) 2) 2))
    g4Trine == qNorm 9 16 ∧ g2Sic3 == qOfNat 0 ∧ g2Sic4 == qOfNat 0 := by
  decide
