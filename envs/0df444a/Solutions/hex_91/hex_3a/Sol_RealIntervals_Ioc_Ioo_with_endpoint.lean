-- Prove2me | solution 1 for RealIntervals.Ioc_Ioo_with_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:34:54.562399+00:00
-- url     : https://prove2.me/submissions/acb2048a-368d-4011-9f48-5b2ffa05e6bc

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {a b : ℝ} (hab : a < b)
    : Ioc a b = (Ioo a b) ∪ {b} := by
  apply Subset.antisymm
  . intro x ⟨a_lt_x, x_le_b⟩
    by_cases xb : x = b
    . right; exact xb
    have : x < b := Ne.lt_of_le xb x_le_b
    left; exact ⟨a_lt_x, this⟩
  . rintro x (x_Ioo | x_b)
    . exact ⟨x_Ioo.1, LT.lt.le x_Ioo.2⟩
    . exact ⟨(by rw [x_b]; exact hab), Eq.le x_b⟩
end RealIntervals
