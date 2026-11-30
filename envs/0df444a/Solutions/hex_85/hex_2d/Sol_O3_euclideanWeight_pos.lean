-- Prove2me | solution 1 for O3.euclideanWeight_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:26.665749+00:00
-- url     : https://prove2.me/submissions/4bf3ba13-1d0c-4fb8-a97f-57b1fb6a6455

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {A : ℝ} (hA : 0 ≤ A) : 0 < euclideanWeight A := by
  unfold euclideanWeight
  positivity
end O3
