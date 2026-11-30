-- Prove2me | solution 1 for N4Code.class3_of_cond2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:05.598898+00:00
-- url     : https://prove2.me/submissions/60ccca81-48d8-4a54-90dc-2bf5d8556849

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8b.hex_18.Thm_N4Code_count_247_zero_of_1356

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 1) (h5 : count C 5 = 0)
    (h3o : Odd (count C 3)) (h6o : Odd (count C 6)) :
    ClassIII C := by
  have h247 := count_247_zero_of_1356 C htot
  constructor
  · simp [totalCounts, Finset.sum_insert] at htot ⊢
    omega
  · right
    exact ⟨h1, h5, h247.2.2, h3o, h6o⟩
end N4Code
