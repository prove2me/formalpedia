-- Prove2me | solution 1 for RoulletRioul2026.symDist_mem
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:13:01.379613+00:00
-- url     : https://prove2.me/submissions/b80966de-aefe-49b1-926c-1e2d5ceb0678

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem symDist_mem_arch (s : ℝ) (h0 : -1 / 2 ≤ s) (h1 : s ≤ 1) : symDist s ∈ stdSimplex ℝ (ZMod 3) := by
  refine ⟨fun j => ?_, ?_⟩
  · unfold symDist; split_ifs <;> linarith
  · rw [sum_zmod3]
    simp (config := {decide := true}) only [symDist, if_true, if_false]; ring

end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution (s : ℝ) (h0 : -1 / 2 ≤ s) (h1 : s ≤ 1) : symDist s ∈ stdSimplex ℝ (ZMod 3) := by
  apply RoulletRioul2026.symDist_mem_arch <;> assumption
