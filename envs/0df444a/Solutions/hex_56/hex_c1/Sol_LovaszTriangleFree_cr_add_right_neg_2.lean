-- Prove2me | solution 2 for LovaszTriangleFree.cr_add_right_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:43:56.365194+00:00
-- url     : https://prove2.me/submissions/2abcfabd-f2a5-4cab-86e5-f0454ad7b8b4

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a : R) :
    C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]
