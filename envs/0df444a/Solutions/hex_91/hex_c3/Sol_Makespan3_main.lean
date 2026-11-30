-- Prove2me | solution 1 for Makespan3.main
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T21:52:16.206672+00:00
-- url     : https://prove2.me/submissions/15ac17ed-fcca-44fb-9277-c1d59aeab011
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_80.hex_93.Thm_Makespan3_sleepy_optimal
import Theorems.hex_84.hex_59.Thm_Makespan3_history_optimal
import Theorems.hex_fc.hex_70.Thm_Makespan3_residual_exact
import Theorems.hex_12.hex_69.Thm_Makespan3_online_lower
import Theorems.hex_33.hex_e8.Thm_Makespan3_residual_online
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Continuity

open Makespan3

namespace Makespan3.MainProof

/-- The cubic `a^3 + a^2 - 6a + 2` has exactly one root in `(0.36, 0.37)`. -/
theorem rootA_unique : ∃! a : ℝ, RootA a := by
  have hcont : ContinuousOn (fun a : ℝ => a^3 + a^2 - 6*a + 2) (Set.Icc (36/100) (37/100)) := by
    fun_prop
  have hsub := intermediate_value_Icc' (by norm_num : (36/100 : ℝ) ≤ 37/100) hcont
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun a : ℝ => a^3 + a^2 - 6*a + 2) (37/100))
      ((fun a : ℝ => a^3 + a^2 - 6*a + 2) (36/100)) := by
    constructor <;> norm_num
  obtain ⟨a, ⟨ha1, ha2⟩, hfa⟩ := hsub h0
  simp only at hfa
  have ha1' : 36/100 < a := by
    rcases lt_or_eq_of_le ha1 with h | h
    · exact h
    · subst h; norm_num at hfa
  have ha2' : a < 37/100 := by
    rcases lt_or_eq_of_le ha2 with h | h
    · exact h
    · subst h; norm_num at hfa
  refine ⟨a, ⟨ha1', ha2', hfa⟩, ?_⟩
  rintro b ⟨hb1, hb2, hfb⟩
  -- f(a) - f(b) = (a - b)(a^2 + ab + b^2 + a + b - 6), and the second factor is negative
  have hfac : (a - b) * (a^2 + a*b + b^2 + a + b - 6) = 0 := by nlinarith
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · nlinarith

end Makespan3.MainProof

theorem solution : Makespan3.SleepyOptimal ∧ Makespan3.HistoryOptimal ∧
    Makespan3.ResidualExact ∧ Makespan3.OnlineBounds := by
  refine ⟨Makespan3.sleepy_optimal, Makespan3.history_optimal, Makespan3.residual_exact, ?_⟩
  obtain ⟨S, hS, _⟩ := Makespan3.residual_online
  exact ⟨Makespan3.MainProof.rootA_unique, Makespan3.online_lower, S, hS⟩
