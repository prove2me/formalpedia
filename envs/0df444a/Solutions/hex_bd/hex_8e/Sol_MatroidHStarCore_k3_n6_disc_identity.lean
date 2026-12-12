-- Prove2me | solution 1 for MatroidHStarCore.k3_n6_disc_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:33:19.7401+00:00
-- url     : https://prove2.me/submissions/d76d97df-b676-4dd1-be29-5beb7517afb0

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (lam : Int) :
    (14 - lam) ^ 2 - 4 * (34 - 4 * lam) = (lam - 6) ^ 2 + 24 := by ring
