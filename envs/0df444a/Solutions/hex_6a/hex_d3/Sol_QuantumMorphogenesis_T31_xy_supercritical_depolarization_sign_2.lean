-- Prove2me | solution 2 for QuantumMorphogenesis.T31_xy_supercritical_depolarization_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:25:29.561329+00:00
-- url     : https://prove2.me/submissions/c8f73edf-5edf-4b8e-998e-c7142e7c26f6

import Theorems.hex_b5.hex_1b.Thm_QuantumMorphogenesis_mul_pos_int

open QuantumMorphogenesis

theorem solution (cx cy z0 ab_prod : Int)
    (hreac : 0 < (cy - cx) * z0) (hab : 0 < ab_prod) :
    z0 * ((cx - cy) * ab_prod) < 0 := by
  have h1 : 0 < ((cy - cx) * z0) * ab_prod := mul_pos_int hreac hab
  have h2 : z0 * ((cx - cy) * ab_prod) = -(((cy - cx) * z0) * ab_prod) := by
    have t1 : cx - cy = -(cy - cx) := by omega
    rw [t1, Int.neg_mul, Int.mul_neg]
    ac_rfl
  omega
