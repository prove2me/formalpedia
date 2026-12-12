-- Prove2me | solution 2 for C89cBilinearRefinement.thm_gauge_AB_swap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:30:09.807574+00:00
-- url     : https://prove2.me/submissions/f1fc0d67-c17b-4a05-b460-b19aedd6ec7a

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution
    (b c x1 x2 y1 y2p t1 t2 t2p : Bool) :
    let gA := xor (t1 && x1) (t2 && x2)
    let gB := xor (xor (t1 && y1) (t2p && y2p)) (xor t1 (t2 && t2p))
    xor (xor (xor b gA) (xor c gB))
        (xor ((xor y1 t1) && (xor x1 t1)) ((xor y2p t2) && (xor x2 t2p)))
    = xor (xor b c) (xor (x1 && y1) (x2 && y2p)) := by
  cases b <;> cases c <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2p <;>
  cases t1 <;> cases t2 <;> cases t2p <;> rfl
