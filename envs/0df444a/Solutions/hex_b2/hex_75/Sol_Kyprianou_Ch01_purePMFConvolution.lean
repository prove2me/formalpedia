-- Prove2me | solution 1 for Kyprianou.Ch01.purePMFConvolution
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T20:34:03.790301+00:00
-- url     : https://prove2.me/submissions/7f7c61de-5893-4e6a-a8cb-cc58bdd82680

import Mathlib
open MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem solution (a b k : ℕ) : (PMF.pure (a + b)) k = ((PMF.pure a).bind (fun n => (PMF.pure b).map (fun m => n + m))) k := by
  rw [PMF.pure_bind, PMF.pure_map]
