-- Prove2me | solution 1 for SubtractionSolitonCore.phase1_arbitrary_slope_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:54:58.231751+00:00
-- url     : https://prove2.me/submissions/9bd990f1-a168-4de6-a618-7d7f30f86c67

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Push
import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k q : Int) :
    let c := (q * (2 * k + 1) + k) * (2 * k - 1) - 1
    phase1PreperiodP k q k - (k - 1) * c = (k - 2) * (2 * k - 1) + 3 * k - 5 := by
  intro c; simp only [c, phase1PreperiodP]; ring
