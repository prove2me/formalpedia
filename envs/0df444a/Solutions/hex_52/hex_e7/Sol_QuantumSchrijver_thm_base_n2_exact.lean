-- Prove2me | solution 1 for QuantumSchrijver.thm_base_n2_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:40:21.757351+00:00
-- url     : https://prove2.me/submissions/dbe73bd5-4be1-4842-8deb-ab08c40364cb

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (p q S : Int) (h : p + q = S) :
    (S - p) * (S - q) = p * q := by
  subst h; ring
