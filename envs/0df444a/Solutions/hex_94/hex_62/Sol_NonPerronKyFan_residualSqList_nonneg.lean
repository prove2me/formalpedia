-- Prove2me | solution 1 for NonPerronKyFan.residualSqList_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:37:35.050433+00:00
-- url     : https://prove2.me/submissions/f992cd53-4b9e-4fc6-8e2d-d869b0688637

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4
import Theorems.hex_9b.hex_89.Thm_NonPerronKyFan_int_sq_nonneg

open NonPerronKyFan

theorem solution (k S0 V1 : Int) :
    ∀ cs fs : List Int, 0 ≤ residualSqList k S0 V1 cs fs
  | [], _ => Int.le_refl 0
  | _ :: _, [] => Int.le_refl 0
  | c :: cs, f :: fs =>
      Int.add_nonneg (int_sq_nonneg (k - S0 * c - k * V1 * f))
        (solution k S0 V1 cs fs)
