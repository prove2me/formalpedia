-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopCoeNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:43:53.328316+00:00
-- url     : https://prove2.me/submissions/df031950-48ff-4cb2-b01f-c0fe6c54f6db

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : (s : WithTop NNReal) ≠ ⊤ := by 
  first | rfl | trivial | tauto
