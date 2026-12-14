-- Prove2me | solution 3 for DeletionCode.DecoderExamples.checked_write_rejects_out_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:13:22.207491+00:00
-- url     : https://prove2.me/submissions/be5f02f6-fa84-46a6-a253-4b912d590c3a

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (writeBits empty 5 4 sampleSeed).isNone = true := by
  first | rfl | decide
