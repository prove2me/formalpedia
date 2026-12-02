-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailCoeStrictMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:54:25.197163+00:00
-- url     : https://prove2.me/submissions/f260eff3-0b24-434d-bdf8-a40aca71801a

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (h : s < t) :
    (s : WithTop NNReal) < (t : WithTop NNReal) := by
  exact_mod_cast h
