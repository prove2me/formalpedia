-- Prove2me | solution 1 for O3.euclideanGap_scalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:27.301359+00:00
-- url     : https://prove2.me/submissions/512946ee-89dc-409c-b89e-673dc86f749a

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution : EuclideanGapScalarStatement := by
  intro M D fGap A m hM hD hm hA hgap
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hApos : 0 < A := lt_of_lt_of_le (by positivity : 0 < ((m : ℝ) + 1) ^ 2 / 4) hA
  calc
    fGap ≤ M * D ^ 2 / (2 * A) := hgap
    _ ≤ 2 * M * D ^ 2 / ((m : ℝ) + 1) ^ 2 := by
      have hnum : 0 ≤ M * D ^ 2 := mul_nonneg hM.le (sq_nonneg D)
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * A)
        (by positivity : 0 < ((m : ℝ) + 1) ^ 2)).2
      nlinarith
end O3
