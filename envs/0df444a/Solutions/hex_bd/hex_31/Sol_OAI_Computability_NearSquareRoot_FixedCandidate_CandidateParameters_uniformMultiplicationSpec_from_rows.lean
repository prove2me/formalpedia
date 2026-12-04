-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniformMultiplicationSpec_from_rows
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-04T00:40:17.890118+00:00
-- url     : https://prove2.me/submissions/98305305-7f86-4779-90d9-b4be4631333a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_08.hex_ea.Def_OAI_HighLevelBridge
import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_9b.hex_63.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_uniformMultiplicationSpec_of_row_guesses

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution
    (degree : ℕ)
    (arena : TransportKind → Guess → ℕ → ℕ)
    (clock : TransportKind → Guess → ℕ → ℕ)
    (run : ∀ k : TransportKind, ProcedureRun degree k (arena k) (clock k))
    (good : ∀ j : ℕ, ∃ p : Guess, ∃ ρ : ℝ,
        0 ≤ ρ ∧ ρ < TransportKind.targetExponent j ∧
        (∀ k : TransportKind, LinearArena (arena k p)) ∧
        (∀ k : TransportKind, GoodClock k j (clock k p))) :
    UniformMultiplicationSpec := by
  exact uniformMultiplicationSpec_of_row_guesses degree arena clock run good
