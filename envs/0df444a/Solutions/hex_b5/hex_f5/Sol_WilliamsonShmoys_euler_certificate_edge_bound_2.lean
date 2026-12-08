-- Prove2me | solution 2 for WilliamsonShmoys.euler_certificate_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:52.303362+00:00
-- url     : https://prove2.me/submissions/f28e01d6-c0b4-4941-93d9-c70ff7b6237c

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (K : SimpleGraph V) (f : ℕ)
    (hEuler : Fintype.card V + f = K.edgeSet.ncard + 2)
    (hIncidence : 3 * f = 2 * K.edgeSet.ncard) :
    3 * Fintype.card V <= K.edgeSet.ncard + 6 := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
