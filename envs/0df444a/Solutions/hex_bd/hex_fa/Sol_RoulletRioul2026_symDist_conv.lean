-- Prove2me | solution 1 for RoulletRioul2026.symDist_conv
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:15:10.420022+00:00
-- url     : https://prove2.me/submissions/081ca925-b54b-4412-a683-79ed01bee7d6

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem zmod3_cases (g : ZMod 3) : g = 0 ∨ g = 1 ∨ g = 2 := by
  revert g; decide

theorem symDist_conv_arch (s t : ℝ) : conv (symDist s) (symDist t) = symDist (s * t) := by
  funext g
  rcases zmod3_cases g with rfl | rfl | rfl <;>
  simp (config := {decide := true}) only [conv, sum_zmod3, symDist, if_true, if_false] <;> ring

end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution (s t : ℝ) : conv (symDist s) (symDist t) = symDist (s * t) := by
  apply RoulletRioul2026.symDist_conv_arch <;> assumption
