-- Prove2me | solution 1 for RoulletRioul2026.phi3_ends
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:13:43.819575+00:00
-- url     : https://prove2.me/submissions/7f9cdc9d-08ca-4cc4-a7e2-1623e95067b5

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem phi3_ends_arch : phi3 0 = log 3 ∧ phi3 1 = 0 := by
  constructor
  · simp (config := {decide := true}) only [phi3, ent, sum_zmod3, symDist, if_true, if_false]
    simp only [negMulLog]; norm_num [Real.log_inv]; ring_nf; rw [one_div, Real.log_inv, neg_neg]
  · simp (config := {decide := true}) only [phi3, ent, sum_zmod3, symDist, if_true, if_false]
    norm_num

end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution : phi3 0 = log 3 ∧ phi3 1 = 0 := by
  apply RoulletRioul2026.phi3_ends_arch <;> assumption
