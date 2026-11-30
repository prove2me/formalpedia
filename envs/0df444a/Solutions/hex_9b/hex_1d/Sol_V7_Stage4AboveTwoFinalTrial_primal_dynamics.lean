-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.primal_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:25:30.725938+00:00
-- url     : https://prove2.me/submissions/f77602fe-c064-4b47-abd1-e946be02ed04

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_e1.hex_5a.Thm_V7_Stage4AboveTwoFinalTrial_primalState_succ
import Theorems.hex_06.hex_e3.Thm_V7_Stage3BelowTwoS3F_coefficient_assumptions
import Theorems.hex_1a.hex_e9.Thm_V7_Stage3BelowTwoS3F_primalState_succ
import Theorems.hex_dd.hex_45.Thm_V7_Stage4AboveTwoFinalTrial_coefficient_assumptions


set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eta : ℝ) (n : ℕ) (hp : 2 < p)
    (heta : 0 < eta) (hn : 1 ≤ n) (oracle : PairOracle d) (fstar : ℝ) :
    AbovePrimalPhaseDynamics (primalData p eta n oracle fstar) := by
  refine ⟨hn, coefficient_assumptions p eta n hp heta hn, rfl, rfl, rfl, ?_⟩
  intro k hk
  change
    (primalState p eta n oracle (k + 1)).s =
        (primalState p eta n oracle k).s -
          increment p eta n k • oracle.gradient (primalState p eta n oracle k).x ∧
    (primalState p eta n oracle (k + 1)).v =
        aboveMirrorMap p (primalState p eta n oracle (k + 1)).s ∧
    (primalState p eta n oracle (k + 1)).x =
        (weight p eta n k / weight p eta n (k + 1)) •
            (primalState p eta n oracle k).x +
        (increment p eta n (k + 1) / weight p eta n (k + 1)) •
            (primalState p eta n oracle (k + 1)).v +
        (increment p eta n k / weight p eta n (k + 1)) •
          ((primalState p eta n oracle (k + 1)).v -
            (primalState p eta n oracle k).v)
  rw [primalState_succ]
  exact ⟨rfl, rfl, rfl⟩
end V7.Stage4AboveTwoFinalTrial
