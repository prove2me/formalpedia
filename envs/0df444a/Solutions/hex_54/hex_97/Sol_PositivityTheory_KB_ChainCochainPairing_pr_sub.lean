-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.pr_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:32.01308+00:00
-- url     : https://prove2.me/submissions/10ffecbd-6096-4812-99a1-d4ef86409390

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution (n : ℕ) (F F' : (Fin (n + 1) → Y) → ℝ) (a b : Fin n → Y) :
    pr n (fun x => F x - F' x) a b = pr n F a b - pr n F' a b := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    simp only [pr]
    rw [ih]
    ring
end PositivityTheory.KB.ChainCochainPairing
