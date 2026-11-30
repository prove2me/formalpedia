-- Prove2me | solution 1 for SensitivityRankMapCheckpoint.paley2659Arc_iff_mask
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:20:59.130476+00:00
-- url     : https://prove2.me/submissions/22465fb7-54ff-4079-bd44-a08241ffcf18

import Definitions.hex_01.hex_32.Def_Sensitivity214439_Phase0_Solutions_CheckpointTournaments
import Definitions.hex_f9.hex_0f.Def_Sensitivity214439_Phase0_Solutions_TournamentSocketGuards
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Sensitivity213981Formal.TournamentHighRows
end Sensitivity213981Formal.TournamentHighRows
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityRankMapCheckpoint
end SensitivityRankMapCheckpoint
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Full tournament laws for the actual graphs, including the typed API. -/
open SensitivityRankMapCheckpoint
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open Sensitivity213981Formal.TournamentHighRows
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000


theorem _root_.solution (x y : Fin 2659) :
    paley2659Arc x y ↔ circulantArc paley2659Mask x y  := by
  have hmask : (List.range' 1 2658).foldl (fun acc z => acc ||| 2 ^ ((z * z) % 2659)) 0 = paley2659Mask := by
    decide +kernel
  have hfold : ∀ (l : List ℕ) (a d : ℕ), (l.foldl (fun acc z => acc ||| 2 ^ ((z * z) % 2659)) a).testBit d = true ↔
      a.testBit d = true ∨ ∃ z ∈ l, (z * z) % 2659 = d := by
    intro l
    induction l with
    | nil => intro a d; simp
    | cons b l ih =>
      intro a d
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨z, hz, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_self, h⟩
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h⟩
      · rintro (h | ⟨z, hz, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hz with e | e
          · exact Or.inl (Or.inr (e ▸ h))
          · exact Or.inr ⟨z, e, h⟩
  unfold paley2659Arc circulantArc
  rw [← hmask, hfold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range'_1]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z.val, ⟨by omega, by have := z.isLt; omega⟩, h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨⟨z, by omega⟩, by show z ≠ 0; omega, h⟩


