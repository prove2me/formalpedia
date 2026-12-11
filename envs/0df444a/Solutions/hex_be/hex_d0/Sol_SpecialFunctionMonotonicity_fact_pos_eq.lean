-- Prove2me | solution 1 for SpecialFunctionMonotonicity.fact_pos_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:59:53.996111+00:00
-- url     : https://prove2.me/submissions/99057a73-9504-4127-affe-d4b538232fb1

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution : ∀ m : Nat, 1 ≤ m → fact m = m * fact (m - 1)
  | 0, h => by omega
  | m + 1, _ => rfl
