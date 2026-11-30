-- Prove2me | solution 1 for N4Code.count_247_zero_of_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:09.129014+00:00
-- url     : https://prove2.me/submissions/9ad077c7-84fa-4aab-95b5-1447c38af752

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,3,5,6} = n) :
    count C 2 = 0 ∧ count C 4 = 0 ∧ count C 7 = 0 := by
  constructor
  · rw [count_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hcv : colVal (C t) = 2 := (Finset.mem_filter.mp ht).2
    have hm := colVal_mem_of_totalCounts C ({1,3,5,6} : Finset ℕ) h t
    simp [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hv1 | hv3 | hv5 | hv6
    · rw [hv1] at hcv; norm_num at hcv
    · rw [hv3] at hcv; norm_num at hcv
    · rw [hv5] at hcv; norm_num at hcv
    · rw [hv6] at hcv; norm_num at hcv
  constructor
  · rw [count_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hcv : colVal (C t) = 4 := (Finset.mem_filter.mp ht).2
    have hm := colVal_mem_of_totalCounts C ({1,3,5,6} : Finset ℕ) h t
    simp [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hv1 | hv3 | hv5 | hv6
    · rw [hv1] at hcv; norm_num at hcv
    · rw [hv3] at hcv; norm_num at hcv
    · rw [hv5] at hcv; norm_num at hcv
    · rw [hv6] at hcv; norm_num at hcv
  · rw [count_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hcv : colVal (C t) = 7 := (Finset.mem_filter.mp ht).2
    have hm := colVal_mem_of_totalCounts C ({1,3,5,6} : Finset ℕ) h t
    simp [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hv1 | hv3 | hv5 | hv6
    · rw [hv1] at hcv; norm_num at hcv
    · rw [hv3] at hcv; norm_num at hcv
    · rw [hv5] at hcv; norm_num at hcv
    · rw [hv6] at hcv; norm_num at hcv
end N4Code
