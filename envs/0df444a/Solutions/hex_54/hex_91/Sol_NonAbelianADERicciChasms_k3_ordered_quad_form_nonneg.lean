-- Prove2me | solution 1 for NonAbelianADERicciChasms.k3_ordered_quad_form_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:50:30.142707+00:00
-- url     : https://prove2.me/submissions/9fe71b4e-c030-434e-978e-f9ddc3a8ffae

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C
import Theorems.hex_91.hex_46.Thm_NonAbelianADERicciChasms_k3_det4_eq_ordered
import Theorems.hex_77.hex_f2.Thm_NonAbelianADERicciChasms_k3_det4_ordered_nonneg
import Theorems.hex_f2.hex_2d.Thm_NonAbelianADERicciChasms_quad_form_schur_identity
import Theorems.hex_db.hex_c6.Thm_NonAbelianADERicciChasms_sq_nonneg

open NonAbelianADERicciChasms

theorem solution (a b c p1 p2 : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ k3_qa2 (c + b + a) (c + b) c
        * (k3_qa2 (c + b + a) (c + b) c * (p1 * p1)
           + 2 * k3_qb2 (c + b + a) (c + b) c * (p1 * p2)
           + k3_qc2 (c + b + a) (c + b) c * (p2 * p2)) := by
  rw [quad_form_schur_identity]
  rw [k3_det4_eq_ordered]
  have hs1 : 0 ≤ (k3_qa2 (c + b + a) (c + b) c * p1 + k3_qb2 (c + b + a) (c + b) c * p2)
                 * (k3_qa2 (c + b + a) (c + b) c * p1 + k3_qb2 (c + b + a) (c + b) c * p2) :=
    sq_nonneg _
  have hd : 0 ≤ k3_det4_ordered a b c := k3_det4_ordered_nonneg a b c ha hb hc
  have hp2 : 0 ≤ p2 * p2 := sq_nonneg p2
  have hs2 : 0 ≤ k3_det4_ordered a b c * (p2 * p2) := Int.mul_nonneg hd hp2
  omega
