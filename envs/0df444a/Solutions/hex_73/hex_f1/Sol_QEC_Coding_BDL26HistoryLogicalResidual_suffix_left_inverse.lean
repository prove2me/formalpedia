-- Prove2me | solution 1 for QEC.Coding.BDL26HistoryLogicalResidual.suffix_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:39:52.638675+00:00
-- url     : https://prove2.me/submissions/a847dc6c-7e46-48c2-95e6-f34a57199b1a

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
namespace QEC.Coding.BDL26HistoryLogicalResidual
theorem _root_.solution (a b : LevelIndex n) (x : FC.H1 S (a.val+2)) :
    (suffixEquiv S n a b).symm (suffixEquiv S n a b x) = x :=
  (suffixEquiv S n a b).symm_apply_apply x
end QEC.Coding.BDL26HistoryLogicalResidual
