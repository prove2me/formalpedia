-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_norm_S_le_parts_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T05:18:05.500181+00:00
-- url     : https://prove2.me/submissions/dee2edbe-ce10-4678-8d56-10ca3a739c28

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_ac.hex_5c.Def_Helfgott_MinorArcZeroSums
import Theorems.hex_14.hex_31.Thm_Helfgott_etaTwo_second_case_decomposition_book
import Theorems.hex_4e.hex_00.Thm_Helfgott_etaTwo_second_case_S0inf_eq_zero_book
import Theorems.hex_7d.hex_2b.Thm_Helfgott_etaTwo_second_case_S0two_bound_book

open Real

open Helfgott

set_option maxHeartbeats 400000 in
theorem solution (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ)
    (hx : 1 ≤ x) (hV : (V : ℝ) ≤ x / 4) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      ‖typeILog α x (U : ℝ)‖ + ‖typeI2 α x (U : ℝ) (V : ℝ)‖ + ‖typeII α x U V‖ +
        3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hdec := etaTwo_second_case_decomposition_book α x U V hx0
  have hz := etaTwo_second_case_S0inf_eq_zero_book α x V hx0 hV
  have h2 := etaTwo_second_case_S0two_bound_book α x hx
  rw [hdec, hz, add_zero]
  calc ‖typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V + S0two α x‖
      ≤ ‖typeILog α x (U : ℝ) - typeI2 α x (U : ℝ) (V : ℝ) + typeII α x U V‖ +
          ‖S0two α x‖ := norm_add_le _ _
    _ ≤ ‖typeILog α x (U : ℝ)‖ + ‖typeI2 α x (U : ℝ) (V : ℝ)‖ + ‖typeII α x U V‖ +
          ‖S0two α x‖ := by
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := by gcongr
