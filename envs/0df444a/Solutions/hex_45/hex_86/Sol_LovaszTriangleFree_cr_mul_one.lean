-- Prove2me | solution 1 for LovaszTriangleFree.cr_mul_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:41:44.401244+00:00
-- url     : https://prove2.me/submissions/49e70cc6-e7d1-4bca-ab91-fc793fd726c5

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a : R) :
    C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]