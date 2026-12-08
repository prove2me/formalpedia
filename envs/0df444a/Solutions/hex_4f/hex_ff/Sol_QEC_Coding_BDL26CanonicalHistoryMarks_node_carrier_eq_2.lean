-- Prove2me | solution 2 for QEC.Coding.BDL26CanonicalHistoryMarks.node_carrier_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:12.441141+00:00
-- url     : https://prove2.me/submissions/fa755089-a6da-4242-a4cb-56ba10fea5a1

import Definitions.hex_71.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_PhysicalMarks
import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26CanonicalHistoryMarks
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open scoped Classical
variable (S : OddScale) (n : Nat) (sigma : Input S n)
theorem solution : Node S n = (decodingGraph S (n + 2)).Node := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
