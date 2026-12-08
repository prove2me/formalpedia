-- Prove2me | solution 3 for Formalism.CohomologicalDescent.LD.rank_two_vector_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:23.862275+00:00
-- url     : https://prove2.me/submissions/3a806cc2-8d04-45fc-9e07-0f1f82c303cb

import Definitions.hex_c1.hex_d4.Def_Formalism_PieriBlockIdeals_StatementLD
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LD
open Formalism.GradedWeylDivisibility
theorem solution (w y i : ℕ) : vec2 w y i = X (0, 0) ^ (w - y - i) * X (1, 0) ^ i * ldDet ^ y := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold vec2; try unfold ldDet; first | rfl | simp_all | ring | omega | grind | aesop)
