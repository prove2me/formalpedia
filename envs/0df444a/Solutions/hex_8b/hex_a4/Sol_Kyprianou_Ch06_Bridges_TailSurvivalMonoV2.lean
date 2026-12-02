-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailSurvivalMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:59:18.370857+00:00
-- url     : https://prove2.me/submissions/45af2a04-b763-487f-a752-61008595ff1f

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (l : WithTop NNReal) (hst : s ≤ t)
    (htl : (t : WithTop NNReal) < l) : (s : WithTop NNReal) < l := by
  have h1 : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by exact_mod_cast hst
  exact lt_of_le_of_lt h1 htl
