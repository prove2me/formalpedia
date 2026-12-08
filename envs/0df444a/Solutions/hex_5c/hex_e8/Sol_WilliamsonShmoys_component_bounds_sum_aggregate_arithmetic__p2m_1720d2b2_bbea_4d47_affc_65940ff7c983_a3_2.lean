-- Prove2me | solution 2 for WilliamsonShmoys.component_bounds_sum_aggregate_arithmetic__p2m_1720d2b2_bbea_4d47_affc_65940ff7c983_a3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:19:17.173698+00:00
-- url     : https://prove2.me/submissions/ed3a37ef-0fb6-4fa5-ad5e-80ebcba54f04

import Mathlib
set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [LinearOrder V]
    (N : SimpleGraph V) (dN : DecidableRel N.Adj)
    (C : Finset (Finset V))
    (hcard : 3 <= Fintype.card V)
    (hmany : 2 <= C.card)
    (haggregate : N.edgeFinset.card + 3 * C.card <= 3 * Fintype.card V) :
    N.edgeFinset.card <= 3 * Fintype.card V - 6 := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
