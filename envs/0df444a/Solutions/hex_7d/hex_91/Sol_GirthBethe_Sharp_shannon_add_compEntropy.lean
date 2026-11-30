-- Prove2me | solution 1 for GirthBethe.Sharp.shannon_add_compEntropy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:19:24.336535+00:00
-- url     : https://prove2.me/submissions/5bfef206-e8ce-43a2-8a24-dd349c374532

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset GirthBethe.Sharp

theorem solution {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    shannon q + compEntropy q = ∑ i, Real.binEntropy (q i) := by
  unfold shannon compEntropy FuchsThesis.Types.entropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog]; ring
