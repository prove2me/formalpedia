-- Prove2me | solution 1 for SinkhornTropicalCore.quadratic_monge_strict_submodular
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:09:05.544943+00:00
-- url     : https://prove2.me/submissions/11ef38e6-6fa8-4659-8053-0a33442d733a

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (i i' j j' : Int) (hi : i < i') (hj : j < j') :
    0 < quadCost i j' + quadCost i' j - quadCost i j - quadCost i' j' := by
  unfold quadCost
  nlinarith [mul_pos (sub_pos.2 hi) (sub_pos.2 hj)]
