-- Prove2me | solution 1 for LovaszTriangleFree.cr_add_right_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:40:09.560436+00:00
-- url     : https://prove2.me/submissions/7715f075-cb55-4b50-a4c8-e32df065d7aa

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a : R) :
    C.add a (C.neg a) = C.zero := by
  rw [C.add_comm]; exact C.add_left_neg a
