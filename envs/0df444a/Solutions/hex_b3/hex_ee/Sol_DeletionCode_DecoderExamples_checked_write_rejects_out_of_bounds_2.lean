-- Prove2me | solution 2 for DeletionCode.DecoderExamples.checked_write_rejects_out_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:08.639223+00:00
-- url     : https://prove2.me/submissions/1d072dac-67f4-497e-ab00-7dd50c60738c

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    (writeBits empty 5 4 sampleSeed).isNone = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
