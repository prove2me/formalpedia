-- Prove2me | solution 1 for DualChowExtensions.evalP_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:13:03.193364+00:00
-- url     : https://prove2.me/submissions/a2930b3a-d499-4bbb-a4a1-1a806c0487a0

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_80.hex_d4.Thm_DualChowExtensions_evalP_add
import Theorems.hex_dd.hex_da.Thm_DualChowExtensions_evalP_neg

open DualChowExtensions

theorem solution (x : Int) (p q : List Int) :
    evalP x (polySub p q) = evalP x p - evalP x q := by
  unfold polySub
  rw [evalP_add, evalP_neg]
  omega
