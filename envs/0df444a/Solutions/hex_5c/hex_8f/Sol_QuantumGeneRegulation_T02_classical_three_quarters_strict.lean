-- Prove2me | solution 1 for QuantumGeneRegulation.T02_classical_three_quarters_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:02:56.905822+00:00
-- url     : https://prove2.me/submissions/21e48fe0-d58a-42c7-9a17-640ab251af81

import Theorems.hex_a4.hex_68.Thm_QuantumGeneRegulation_T01_classical_amgm_identity
import Theorems.hex_47.hex_98.Thm_QuantumGeneRegulation_sq_nonneg

open QuantumGeneRegulation

theorem solution (a g : Int) (ha : 0 < a) (hg : 0 < g) :
    4 * a < (a + 1) * (a + 1 + g) := by
  have h1 : (a + 1) * (a + 1 + g) = (a + 1) * (a + 1) + (a + 1) * g := Int.mul_add _ _ _
  have h2 := T01_classical_amgm_identity a
  have hsq : 0 ≤ (a - 1) * (a - 1) := sq_nonneg (a - 1)
  have hpos : 0 < (a + 1) * g := Int.mul_pos (by omega) hg
  omega
