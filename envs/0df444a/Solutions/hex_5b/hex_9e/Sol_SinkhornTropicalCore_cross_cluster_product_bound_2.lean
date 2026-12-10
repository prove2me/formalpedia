-- Prove2me | solution 2 for SinkhornTropicalCore.cross_cluster_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:12:25.505667+00:00
-- url     : https://prove2.me/submissions/c785073e-2942-49b5-941a-05430ee681ee

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (p_ik p_jk a r : Int)
    (hp1 : 0 ≤ p_ik) (hp2 : 0 ≤ p_jk) (ha1 : p_ik ≤ a) (ha2 : p_jk ≤ a)
    (hr : p_ik ≤ r ∨ p_jk ≤ r) :
    p_ik * p_jk ≤ a * r := by
  rcases hr with h1 | h2
  · have hb : p_ik * p_jk ≤ r * p_jk := Int.mul_le_mul_of_nonneg_right h1 hp2
    have hc : r * p_jk ≤ r * a := Int.mul_le_mul_of_nonneg_left ha2 (Int.le_trans hp1 h1)
    rw [Int.mul_comm r a] at hc
    exact Int.le_trans hb hc
  · have hb : p_ik * p_jk ≤ a * p_jk := Int.mul_le_mul_of_nonneg_right ha1 hp2
    have hc : a * p_jk ≤ a * r := Int.mul_le_mul_of_nonneg_left h2 (Int.le_trans hp1 ha1)
    exact Int.le_trans hb hc
