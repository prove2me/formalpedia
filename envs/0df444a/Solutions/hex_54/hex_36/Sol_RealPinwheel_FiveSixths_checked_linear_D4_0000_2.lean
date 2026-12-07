-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_linear_D4_0000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:46.623646+00:00
-- url     : https://prove2.me/submissions/6c3804fc-2a6f-4131-aa7e-a3d0fa6c8710

import Definitions.hex_08.hex_ef.Def_RealPinwheel_FiveSixths_LinearTreeD4_0000
open RealPinwheel.FiveSixths
theorem solution : linearCoverCheck 69 codeFunctionD4 linearContextD4_0000 linearTreeD4_0000 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
