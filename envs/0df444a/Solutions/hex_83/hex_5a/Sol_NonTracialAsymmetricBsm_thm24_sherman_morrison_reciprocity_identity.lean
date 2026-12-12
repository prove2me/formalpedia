-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm24_sherman_morrison_reciprocity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:24:21.62379+00:00
-- url     : https://prove2.me/submissions/4bd04157-57b6-4201-9179-81bf91fb39f1

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (rw No Do : Int) :
    No * rw * (Do + rw * No) = (Do + rw * No - Do) * (Do + rw * No) ∧
    (0 < rw → 0 < No → 0 < Do → 0 < rw * (Do + rw * No)) := by
  constructor
  · grind
  · intro hrw hNo hDo
    have h1 : 0 < rw * No := int_mul_pos hrw hNo
    exact int_mul_pos hrw (by omega)
