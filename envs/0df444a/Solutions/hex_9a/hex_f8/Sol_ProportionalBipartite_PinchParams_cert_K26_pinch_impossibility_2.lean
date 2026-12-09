-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.cert_K26_pinch_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:46:56.935522+00:00
-- url     : https://prove2.me/submissions/7e91afda-de53-41f4-828c-7c739305b0c4

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_f2.hex_d6.Thm_ProportionalBipartite_PinchParams_theorem_1_1_pinch_impossibility

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (j : Nat) (hj : j ≤ 2) :
    2 * (2 - j) + 3 ≠ 6 :=
  K26Params.theorem_1_1_pinch_impossibility j hj
