-- Prove2me | solution 2 for LovaszTriangleFree.cr_mul_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:44:07.792568+00:00
-- url     : https://prove2.me/submissions/c3305c95-aaba-4176-a5e9-b80a1480e491

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution {R : Type} (C : CommRingLite R) (a : R) :
    C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]
