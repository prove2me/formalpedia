-- Prove2me | solution 1 for C89cBilinearRefinement.thm_gauge_covariant_translation_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:28:05.130554+00:00
-- url     : https://prove2.me/submissions/f70c29a4-95a4-43f1-841b-e44b4f11d254

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution
    (b c x1 x2 y1 y2p t1 t2 t2p : Bool) :
    let gA := xor (x1 && t1) (x2 && t2p)
    let gB := xor (xor (t1 && y1) (t2 && y2p)) (xor t1 (t2 && t2p))
    xor (xor (xor b gA) (xor c gB))
        (xor ((xor x1 t1) && (xor y1 t1)) ((xor x2 t2) && (xor y2p t2p)))
    = xor (xor b c) (xor (x1 && y1) (x2 && y2p)) := by
  intro gA gB
  simp only [gA, gB]
  revert b c x1 x2 y1 y2p t1 t2 t2p
  decide
