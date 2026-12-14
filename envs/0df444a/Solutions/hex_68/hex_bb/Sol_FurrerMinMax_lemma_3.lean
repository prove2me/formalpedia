-- Prove2me | solution 1 for FurrerMinMax.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:35.588891+00:00
-- url     : https://prove2.me/submissions/17f5a63f-6ef0-48b6-9047-6045a74b1bcc

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open FurrerMinMax

theorem solution {ι : Type*} [Countable ι] (T S : Op ι) (hT : 0 ≤ T) :
    0 ≤ S * T * star S := by
  exact star_right_conjugate_nonneg hT S
