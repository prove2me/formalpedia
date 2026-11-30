-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.all_queries_fail_of_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:33:33.860373+00:00
-- url     : https://prove2.me/submissions/d191481d-3581-4bfb-93ce-aeb2226da2f8

import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
import Theorems.hex_75.hex_45.Thm_V7_Stage6StrictDeterministic_hardSlope_of_le


set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (heps : 0 < eps)
    (x0 : StrictPoint) {trace : StrictTranscript} {N : ℕ}
    (hlen : trace.length = N)
    (hleft : ∀ obs ∈ trace, obs.point 0 - x0 0 < H) :
    StrictAllFirstNQueriesFail eps (hardOracle eps x0 H) trace N := by
  refine ⟨hlen, ?_⟩
  intro obs hobs
  have hz := hleft obs hobs
  change eps < |hardSlope eps H (obs.point 0 - x0 0)|
  rw [hardSlope_of_le hz.le, abs_neg, abs_of_pos (by linarith : 0 < 2 * eps)]
  linarith
end V7.Stage6StrictDeterministic
