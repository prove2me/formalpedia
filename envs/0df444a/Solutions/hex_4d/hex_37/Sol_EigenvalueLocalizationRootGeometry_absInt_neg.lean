-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.absInt_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:03:29.429546+00:00
-- url     : https://prove2.me/submissions/46e1db30-75e6-4214-b578-2245320eaae7

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open EigenvalueLocalizationRootGeometry

theorem solution (x : Int) : absInt (-x) = absInt x := by
  unfold absInt; split_ifs <;> omega
