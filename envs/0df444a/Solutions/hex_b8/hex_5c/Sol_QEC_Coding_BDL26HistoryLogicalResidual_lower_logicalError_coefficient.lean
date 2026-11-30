-- Prove2me | solution 1 for QEC.Coding.BDL26HistoryLogicalResidual.lower_logicalError_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:38:54.976442+00:00
-- url     : https://prove2.me/submissions/230a24fd-2886-4a1d-96e5-d0390254d81c

import Definitions.hex_49.hex_25.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual_Words
import Definitions.hex_83.hex_d5.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual
import Theorems.hex_cf.hex_56.Thm_QEC_Coding_BDL26HistoryLogicalResidual_coefficient_equality
import Theorems.hex_08.hex_d0.Thm_QEC_Coding_BDL26HistoryLogicalResidual_logicalError_coefficient
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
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
theorem _root_.solution (sigma : TopInput S n)
    (u : (SuffixData S n).family.Cochain1 (TopIndex n))
    (hu : (SuffixData S n).family.coboundary1 (TopIndex n) u = sigma.val) :
    lowerCoefficient S n sigma (logicalError S n) u hu = 1 :=
  (coefficient_equality S n sigma (logicalError S n) u hu).symm.trans
    (logicalError_coefficient S n sigma)
end QEC.Coding.BDL26HistoryLogicalResidual
