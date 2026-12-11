-- Prove2me | solution 1 for QuantumCRNT.T28_joukowsky_universal_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:40:40.131646+00:00
-- url     : https://prove2.me/submissions/f2a218d2-f6be-4a35-8c56-9c6532724455

import Theorems.hex_0d.hex_5e.Thm_QuantumCRNT_T27_joukowsky_modulus_identity
import Theorems.hex_24.hex_fc.Thm_QuantumCRNT_sq_nonneg_int

open QuantumCRNT

theorem solution (x y a : Int) :
    4 * (a * a) * (x * x) ≤
    (x * x - y * y + a * a) * (x * x - y * y + a * a) + (2 * x * y) * (2 * x * y) := by
  rw [T27_joukowsky_modulus_identity]
  have hsq : 0 ≤ (x * x + y * y - a * a) * (x * x + y * y - a * a) :=
    sq_nonneg_int (x * x + y * y - a * a)
  omega
