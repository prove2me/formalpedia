-- Prove2me | solution 1 for SinkhornTropicalCore.cross_cluster_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:09:52.126854+00:00
-- url     : https://prove2.me/submissions/b92de5f3-a999-41a3-a3e7-d7a0ca6bb744

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (p_ik p_jk a r : Int)
    (hp1 : 0 ≤ p_ik) (hp2 : 0 ≤ p_jk) (ha1 : p_ik ≤ a) (ha2 : p_jk ≤ a)
    (hr : p_ik ≤ r ∨ p_jk ≤ r) :
    p_ik * p_jk ≤ a * r := by
  rcases hr with h | h
  · nlinarith [mul_le_mul ha2 h hp1 (le_trans hp2 ha2) ]
  · nlinarith [mul_le_mul ha1 h hp2 (le_trans hp1 ha1)]
