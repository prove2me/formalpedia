-- Prove2me | solution 1 for Helfgott.integral_etaPlus_sq_log_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T11:13:55.877743+00:00
-- url     : https://prove2.me/submissions/5b0d5137-2da2-4768-909f-0a05de99ac09
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7c.hex_2e.Thm_Helfgott_etaPlus_sq_log_six_pieces_book
import Theorems.hex_e1.hex_9c.Thm_Helfgott_etaPlus_sq_log_of_six_book
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib

open Real
open scoped BigOperators Classical

theorem solution {x : ℝ} (hx : (1 : ℝ) ≤ x) :
    |(∫ t in Set.Ioi 0, Helfgott.etaPlus t ^ 2 * Real.log (x * t)) -
        (0.640206 * Real.log x - 0.021095)| ≤
      1.95e-6 * Real.log x + 5.3e-7 := by
  obtain ⟨A, B, C0, C1, Q0, Q1, hEq, hA1, hA2, hB1, hB2,
      hC0, hC1, hQ0a, hQ0b, hQ1⟩ :=
    Helfgott.etaPlus_sq_log_six_pieces_book hx
  exact Helfgott.etaPlus_sq_log_of_six_book hx hEq hA1 hA2 hB1 hB2
    hC0 hC1 hQ0a hQ0b hQ1
