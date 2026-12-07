-- Prove2me | solution 2 for QEC.Coding.BDL26HistoryLogicalResidual.suffix_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:08:15.255011+00:00
-- url     : https://prove2.me/submissions/bf6e4e6f-c24d-4d49-8aa2-7c7e394d6d7b

import Definitions.hex_95.hex_18.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Definitions.hex_7f.hex_7c.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual_Intervals
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26HistoryLogicalResidual
open MultiscaleDecoder BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge
open scoped Classical
variable (S : OddScale) (n : Nat)
theorem solution (a b : LevelIndex n) (x : FC.H1 S (b.val+2)) :
    suffixEquiv S n a b ((suffixEquiv S n a b).symm x) = x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
