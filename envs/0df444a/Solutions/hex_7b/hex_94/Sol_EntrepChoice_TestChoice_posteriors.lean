-- Prove2me | solution 1 for EntrepChoice.TestChoice.posteriors
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:31.48907+00:00
-- url     : https://prove2.me/submissions/7fe42ede-36b5-4723-8c41-47afe4e462e4

import Mathlib
import Definitions.hex_fb.hex_d5.Def_EntrepChoice_TestChoice_Setting

open EntrepChoice.TestChoice

theorem solution (P : Params) (T : Test) :
    p1 P T .HB = P.p0 * (1 - P.e0) * T.lv
        / ((1 - P.p0) * P.e0 * (1 - T.ls) + P.p0 * (1 - P.e0) * T.lv) ∧
    p1 P T .LG = P.p0 * (1 - P.e0) * (1 - T.lv)
        / ((1 - P.p0) * P.e0 * T.ls + P.p0 * (1 - P.e0) * (1 - T.lv)) ∧
    e1 P T .HB = (1 - P.p0) * P.e0 * (1 - T.ls)
        / ((1 - P.p0) * P.e0 * (1 - T.ls) + P.p0 * (1 - P.e0) * T.lv) ∧
    e1 P T .LG = (1 - P.p0) * P.e0 * T.ls
        / ((1 - P.p0) * P.e0 * T.ls + P.p0 * (1 - P.e0) * (1 - T.lv)) := by
  simp [p1, e1, ideaMass, stratMass, sigMass, sumStates, joint, prior, sigProb, add_comm]
