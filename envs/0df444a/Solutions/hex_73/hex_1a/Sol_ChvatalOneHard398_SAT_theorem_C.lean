-- Prove2me | solution 1 for ChvatalOneHard398.SAT.theorem_C
-- status  : ACCEPTED   (prove)
-- author  : @Mr Robbins
-- created : 2026-11-23T02:40:13.11305+00:00
-- url     : https://prove2.me/submissions/7fc887d7-d901-4a46-af85-fde71cb75b5e

import Mathlib
import Definitions.hex_30.hex_7a.Def_ChvatalOneHard398_SAT_Oracle
import Theorems.hex_e9.hex_3c.Thm_ChvatalOneHard398_SAT_theorem_26
import Theorems.hex_09.hex_b3.Thm_ChvatalOneHard398_SAT_thin_query_targetPromise
import Theorems.hex_11.hex_84.Thm_ChvatalOneHard398_SAT_reduction_solverConsequence

open ChvatalOneHard398.SAT

theorem solution : BDDReduction TargetPromise ∧ SolverConsequence := by
  rcases theorem_26 with ⟨A, rounds, hpoly, hsolve, hqueries⟩
  have hred : BDDReduction TargetPromise := by
    refine ⟨A, rounds, hpoly, ?_⟩
    intro orc horc
    apply hsolve orc
    intro F hF
    exact horc F (thin_query_targetPromise F hF)
  exact ⟨hred, reduction_solverConsequence hred⟩