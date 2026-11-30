-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.output_displacement_lt_postTranscriptH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:19.24671+00:00
-- url     : https://prove2.me/submissions/c66a73ee-496e-4a32-aac3-cd2ab24168af

import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod)
    (N : ℕ) (trace : StrictTranscript) :
    method.output N trace 0 - method.x0 0 < postTranscriptH method N trace := by
  have hmax : method.output N trace 0 - method.x0 0 ≤
      max (traceDisplacementBound method.x0 trace)
        (method.output N trace 0 - method.x0 0) := le_max_right _ _
  unfold postTranscriptH
  linarith
end V7.Stage6StrictDeterministic
