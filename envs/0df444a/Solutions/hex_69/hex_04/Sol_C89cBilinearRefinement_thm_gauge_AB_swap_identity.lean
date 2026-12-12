-- Prove2me | solution 1 for C89cBilinearRefinement.thm_gauge_AB_swap_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:27:43.895311+00:00
-- url     : https://prove2.me/submissions/e311c2ea-7369-4d51-9b5e-64dd53ad429e

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution
    (b c x1 x2 y1 y2p t1 t2 t2p : Bool) :
    let gA := xor (t1 && x1) (t2 && x2)
    let gB := xor (xor (t1 && y1) (t2p && y2p)) (xor t1 (t2 && t2p))
    xor (xor (xor b gA) (xor c gB))
        (xor ((xor y1 t1) && (xor x1 t1)) ((xor y2p t2) && (xor x2 t2p)))
    = xor (xor b c) (xor (x1 && y1) (x2 && y2p)) := by
  intro gA gB
  simp only [gA, gB]
  revert b c x1 x2 y1 y2p t1 t2 t2p
  decide
