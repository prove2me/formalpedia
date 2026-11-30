-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.postTranscriptH_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:58.069056+00:00
-- url     : https://prove2.me/submissions/3ea105ce-375d-429f-8c81-ba8e7c6b9f57

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Theorems.hex_d4.hex_6d.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nonneg

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod) (N : ℕ)
    (trace : StrictTranscript) : 0 < postTranscriptH method N trace := by
  have hnonneg : 0 ≤ max (traceDisplacementBound method.x0 trace)
      (method.output N trace 0 - method.x0 0) :=
    (traceDisplacementBound_nonneg method.x0 trace).trans (le_max_left _ _)
  unfold postTranscriptH
  linarith
end V7.Stage6StrictDeterministic
