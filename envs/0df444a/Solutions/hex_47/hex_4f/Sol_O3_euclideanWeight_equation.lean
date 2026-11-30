-- Prove2me | solution 1 for O3.euclideanWeight_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:17.008818+00:00
-- url     : https://prove2.me/submissions/dc54c0ae-90f0-4145-8361-0537c0958430

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {A : ℝ} (hA : 0 ≤ A) :
    (euclideanWeight A) ^ 2 = A + euclideanWeight A := by
  have hrad : 0 ≤ 1 + 4 * A := by linarith
  have hsqrt := Real.sq_sqrt hrad
  unfold euclideanWeight
  nlinarith
end O3
