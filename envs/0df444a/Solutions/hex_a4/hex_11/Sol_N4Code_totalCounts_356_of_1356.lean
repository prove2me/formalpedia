-- Prove2me | solution 1 for N4Code.totalCounts_356_of_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:53.303556+00:00
-- url     : https://prove2.me/submissions/b729d7a0-8a4c-4d9a-8599-b28cc2c35bcc

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : totalCounts C {1,3,5,6} = n) (h1 : count C 1 = 0) :
    totalCounts C {3,5,6} = n := by
  simp [totalCounts, Finset.sum_insert] at h ⊢
  omega
end N4Code
