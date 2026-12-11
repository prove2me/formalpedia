-- Prove2me | solution 1 for WignerMomentMagic.sumSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:52:16.599817+00:00
-- url     : https://prove2.me/submissions/2272ee9d-6e1f-4ec6-a15a-c68e0367ded9

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_a5.hex_e0.Thm_WignerMomentMagic_sq_nonneg

open WignerMomentMagic

theorem solution (as : List Int) : 0 ≤ sumSq as := by
  induction as with
  | nil => decide
  | cons a as ih =>
    simp only [sumSq]
    have h := sq_nonneg a
    omega
