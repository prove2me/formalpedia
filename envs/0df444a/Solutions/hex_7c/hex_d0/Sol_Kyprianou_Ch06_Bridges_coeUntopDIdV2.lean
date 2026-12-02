-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.coeUntopDIdV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:00:55.591155+00:00
-- url     : https://prove2.me/submissions/62baade2-ba81-43f9-8e2d-ff2d9f668f5a

import Mathlib
theorem solution (a : NNReal) : (WithTop.untopD 0 (a : WithTop NNReal) = a) := by
  exact WithTop.untopD_coe 0 a
