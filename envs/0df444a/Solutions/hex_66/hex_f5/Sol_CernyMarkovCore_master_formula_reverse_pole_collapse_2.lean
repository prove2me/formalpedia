-- Prove2me | solution 2 for CernyMarkovCore.master_formula_reverse_pole_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:38:39.62489+00:00
-- url     : https://prove2.me/submissions/133d6b8d-d839-4ecd-9826-9ee389cd1649

import Mathlib.Tactic.Ring
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n p Q : Int) :
    masterPoly6 1 (n - 2) p Q
    = p * (6 * (n - 2) * Q * Q + 3 * (binom2x2 (n - 1) + 2) * p * Q + binom3x6 n * p * p) := by
  intros
  simp only [binom3x6, binom2x2, cernyFullNum6, cernyWrapPsi6, masterPoly6, monotoneQuot2]
  ring
