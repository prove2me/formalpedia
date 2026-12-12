-- Prove2me | solution 1 for MechanismStoppingDualityCore.weitzman_box_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T02:06:59.34347+00:00
-- url     : https://prove2.me/submissions/af31927b-464a-4423-b5f8-746a68a6b5f0

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Mathlib.Tactic.Ring

open MechanismStoppingDualityCore

theorem solution (v σ : RatQ) : qEq v (qAdd (kappa v σ) (qPosPart (qSub v σ))) := by
  have hcmp : qLeDec (qSub v σ) qZero = qLeDec v σ := by
    unfold qLeDec
    simp [qSub, qAdd, qNeg, qZero, add_neg_le_iff_le_add]
  by_cases h : v.num * (σ.den : Int) ≤ σ.num * (v.den : Int)
  · have h1 : qLeDec v σ = true := by simp [qLeDec, h]
    simp only [kappa, qMin, qPosPart, qMax, hcmp, h1, if_true]
    simp [qEq, qAdd, qZero]
  · have h1 : qLeDec v σ = false := by simp [qLeDec, h]
    simp only [kappa, qMin, qPosPart, qMax, hcmp, h1, Bool.false_eq_true, if_false]
    simp [qEq, qAdd, qSub, qNeg]
    ring
