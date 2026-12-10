-- Prove2me | solution 1 for LeeHildebrand2026.ex2_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:25:52.398506+00:00
-- url     : https://prove2.me/submissions/423184fd-c717-4f33-b2af-1e83618912fa

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    (IsNash ex2A ex2B ![0, 0, 1] ![0, 0, 1] ∧
      payoff ex2A ![0, 0, 1] ![0, 0, 1] = 2 ∧ payoff ex2B ![0, 0, 1] ![0, 0, 1] = 9) ∧
    (IsNash ex2A ex2B ![6/7, 1/7, 0] ![0, 5/6, 1/6] ∧
      payoff ex2A ![6/7, 1/7, 0] ![0, 5/6, 1/6] = 0 ∧
      payoff ex2B ![6/7, 1/7, 0] ![0, 5/6, 1/6] = 2) ∧
    (IsNash ex2A ex2B ![6/7, 0, 1/7] ![0, 2/5, 3/5] ∧
      payoff ex2A ![6/7, 0, 1/7] ![0, 2/5, 3/5] = 0 ∧
      payoff ex2B ![6/7, 0, 1/7] ![0, 2/5, 3/5] = 3) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  all_goals first
    | (refine ⟨fun i => ?_, ?_⟩ <;> [fin_cases i <;> simp <;> norm_num; (simp [Fin.sum_univ_three]<;> norm_num)])
    | (intro z hz; obtain ⟨hn, hs⟩ := hz
       have := hn 0; have := hn 1; have := hn 2
       simp only [Fin.sum_univ_three] at hs
       simp [payoff, Fin.sum_univ_three, ex2A, ex2B]<;> norm_num <;> linarith)
    | (simp [payoff, Fin.sum_univ_three, ex2A, ex2B]<;> norm_num)


