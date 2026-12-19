-- Prove2me | solution 1 for P05_TwoDirectionFiber
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T04:03:35.878524+00:00
-- url     : https://prove2.me/submissions/e7caeac5-45b6-413e-aae4-29a9fa3c3891

import Definitions.hex_6b.hex_44.Def_P05_TwoDirectionFiberModel

namespace P05TwoDirections

theorem exact_fiber (de df : Bool) :
    localCover de df ↔ (de && df) = false := by
  cases de <;> cases df <;> simp [localCover, Bool.exists_bool]

theorem misses_double_shift : ¬ localCover true true := by
  simp [exact_fiber]

theorem contains_other_points :
    localCover false false ∧ localCover true false ∧ localCover false true := by
  simp [exact_fiber]

end P05TwoDirections

open P05TwoDirections

theorem solution : P05TwoDirections.Statement :=
  ⟨exact_fiber, misses_double_shift, contains_other_points⟩
