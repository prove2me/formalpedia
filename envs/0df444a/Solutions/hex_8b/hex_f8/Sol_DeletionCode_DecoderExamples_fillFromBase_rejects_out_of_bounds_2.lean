-- Prove2me | solution 2 for DeletionCode.DecoderExamples.fillFromBase_rejects_out_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:07.963463+00:00
-- url     : https://prove2.me/submissions/2362ca77-8480-4eed-842a-cada8f9943ea

import Definitions.hex_e3.hex_30.Def_DeletionCode_ConcreteFill
import Definitions.hex_1e.hex_41.Def_DeletionCode_ConcreteStart
import Mathlib.Data.List.OfFn
import Definitions.hex_5e.hex_1c.Def_DeletionCode_DecoderExamples
set_option autoImplicit true
open DeletionCode DeletionCode.DecoderExamples
open Windows PartialWords
theorem solution :
    (ConcreteFill.fillFromBase sampleWord 10 3 5 sampleMemory 4 0 1).isNone = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
