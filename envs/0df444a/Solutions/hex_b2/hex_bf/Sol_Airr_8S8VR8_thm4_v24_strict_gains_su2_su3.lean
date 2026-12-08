-- Prove2me | solution 1 for Airr_8S8VR8.thm4_v24_strict_gains_su2_su3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:28:42.917954+00:00
-- url     : https://prove2.me/submissions/3c909d68-5b11-46e5-906e-71413056e8e6

import Theorems.hex_ae.hex_56.Thm_Airr_8S8VR8_lt_of_add_succ_z

open Airr_8S8VR8

theorem solution :
    (1881 < 4673) ∧ (4673 < 5624) ∧ (4232 < 7850) ∧ (7850 < 8401) ∧
    (1412 < 3441) ∧ (3441 < 4204) ∧ (3175 < 5999) ∧ (5999 < 6484) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_add_succ_z (k := 2791) rfl
  · exact lt_of_add_succ_z (k := 950) rfl
  · exact lt_of_add_succ_z (k := 3617) rfl
  · exact lt_of_add_succ_z (k := 550) rfl
  · exact lt_of_add_succ_z (k := 2028) rfl
  · exact lt_of_add_succ_z (k := 762) rfl
  · exact lt_of_add_succ_z (k := 2823) rfl
  · exact lt_of_add_succ_z (k := 484) rfl
