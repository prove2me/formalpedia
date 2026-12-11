-- Prove2me | solution 2 for QuantumSynapticPlasticity.T35_zeno_asymptotic_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:21:44.376364+00:00
-- url     : https://prove2.me/submissions/07808995-2634-454b-9bd8-a8184fd45951

import Theorems.hex_cb.hex_e9.Thm_QuantumSynapticPlasticity_mul_pos_int
import Theorems.hex_60.hex_6b.Thm_QuantumSynapticPlasticity_sq_pos_of_ne_zero

open QuantumSynapticPlasticity

theorem solution (a gp w : Int) (ha : 0 < a) (hgp : 0 < gp) (hw : w ≠ 0) :
    0 < w * w ∧ 0 < 2 * a * gp := by
  have h1 : 0 < w * w := sq_pos_of_ne_zero w hw
  have h2 : 0 < 2 * a * gp := mul_pos_int (by omega) hgp
  refine ⟨h1, h2⟩
