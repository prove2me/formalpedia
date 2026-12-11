-- Prove2me | solution 1 for QuantumCoherenceGeometry.coherence_five_term_chain_strict_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:25:23.281022+00:00
-- url     : https://prove2.me/submissions/c042c06d-c6d0-4a88-ab12-5b47074d3217

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d c fs fm ct : Int)
    (hd : 3 ≤ d) (h1 : c ≤ 2 * (d - 1) * fs) (h2 : fs ≤ fm)
    (h3 : fm ≤ ct) (h4 : 2 * ct ≤ c) :
    c ≤ 2 * (d - 1) * ct ∧
    2 * (d - 1) * ct ≤ (d - 1) * c ∧
    d < 2 * (d - 1) ∧
    2 * (d - 1) < d * (d - 1) := by
  have hfs_ct : 0 ≤ 2 * (d - 1) * (ct - fs) := Int.mul_nonneg (by omega) (by omega)
  have hrew1 : 2 * (d - 1) * ct - 2 * (d - 1) * fs = 2 * (d - 1) * (ct - fs) := by grind
  have hct_c : 0 ≤ (d - 1) * (c - 2 * ct) := Int.mul_nonneg (by omega) (by omega)
  have hrew2 : (d - 1) * c - 2 * (d - 1) * ct = (d - 1) * (c - 2 * ct) := by grind
  have hgap : d * (d - 1) - 2 * (d - 1) = (d - 2) * (d - 1) := by grind
  have hpos : 0 < (d - 2) * (d - 1) := mul_pos_int (by omega) (by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩
