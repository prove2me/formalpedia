-- Prove2me | solution 1 for GlobalTheory.CenterScalar.map_mulE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:20:23.241638+00:00
-- url     : https://prove2.me/submissions/bfd716d3-0c14-425a-afdb-171f98bb6090

import Mathlib
set_option autoImplicit false
open Matrix
variable {E : Type} [Field E] {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (ι : E →+* R)

theorem solution (M N : Matrix n n E) : (M * N).map ι = M.map ι * N.map ι := by
  exact (RingHom.mapMatrix ι).map_mul M N
