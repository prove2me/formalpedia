-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.q8_gram_hadamard_sos_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:59:43.451711+00:00
-- url     : https://prove2.me/submissions/af58b5ea-27f9-4975-b2df-a4f3fdad81a5

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991
import Theorems.hex_4d.hex_13.Thm_NonAbelianFourierCoxeterRicci_sq_nonneg

open NonAbelianFourierCoxeterRicci

theorem solution (c1 c2 c3 c4 c5 c6 z : Int) :
    (2 * c1 * c1 + 2 * c2 * c2 + 2 * c3 * c3 + 2 * c4 * c4 + 2 * c5 * c5 + 2 * c6 * c6
      + 4 * z * (c1 + c2 + c3 + c4 + c5 + c6) + 12 * z * z =
      2 * ((c1 + z) * (c1 + z) + (c2 + z) * (c2 + z) + (c3 + z) * (c3 + z) +
           (c4 + z) * (c4 + z) + (c5 + z) * (c5 + z) + (c6 + z) * (c6 + z))) ∧
    (0 ≤ 2 * ((c1 + z) * (c1 + z) + (c2 + z) * (c2 + z) + (c3 + z) * (c3 + z) +
              (c4 + z) * (c4 + z) + (c5 + z) * (c5 + z) + (c6 + z) * (c6 + z))) ∧
    (2 * ((1 + (-1 : Int)) * (1 + (-1)) + (1 + (-1)) * (1 + (-1)) + (1 + (-1)) * (1 + (-1)) +
          (1 + (-1)) * (1 + (-1)) + (1 + (-1)) * (1 + (-1)) + (1 + (-1)) * (1 + (-1))) = 0) := by
  refine ⟨by grind, ?_, by decide⟩
  have h1 := sq_nonneg (c1 + z)
  have h2 := sq_nonneg (c2 + z)
  have h3 := sq_nonneg (c3 + z)
  have h4 := sq_nonneg (c4 + z)
  have h5 := sq_nonneg (c5 + z)
  have h6 := sq_nonneg (c6 + z)
  omega
