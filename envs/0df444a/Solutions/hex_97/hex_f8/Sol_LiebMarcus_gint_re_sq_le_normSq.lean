-- Prove2me | solution 1 for LiebMarcus.gint_re_sq_le_normSq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:42:50.69423+00:00
-- url     : https://prove2.me/submissions/b8e8c09f-8363-4ff1-a934-ff2f42f928e3

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_fc.hex_00.Thm_LiebMarcus_int_sq_nonneg

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (z : GInt) :
    z.re * z.re ≤ z.normSq := by
  simp only [GInt.normSq]
  have h := int_sq_nonneg z.im
  omega
