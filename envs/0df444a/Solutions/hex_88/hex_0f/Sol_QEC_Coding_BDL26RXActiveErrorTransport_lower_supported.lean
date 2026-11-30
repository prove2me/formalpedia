-- Prove2me | solution 1 for QEC.Coding.BDL26RXActiveErrorTransport.lower_supported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T03:15:55.649395+00:00
-- url     : https://prove2.me/submissions/77edfa02-bb14-4298-b9bf-489612f0e806

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_dd.hex_85.Def_QEC_Coding_FiniteAlternatingConstruction_RXActiveErrorTransport
import Theorems.hex_be.hex_47.Thm_QEC_Coding_BDL26RXActiveErrorTransport_localized
import Theorems.hex_b8.hex_2e.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_lower_supported
import Theorems.hex_95.hex_a7.Thm_QEC_Coding_BDL26RXQBlockTransport_lower_supported
import Theorems.hex_55.hex_a0.Thm_QEC_Coding_BDL26RXXStarTransport_lower_supported


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXActiveErrorTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open BDL26BoundedValence BDL26GraphQuantitativeBounds
open scoped BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)
namespace QEC.Coding.BDL26RXActiveErrorTransport
theorem _root_.solution (a b : Upper S depth i) : hammingSupport (L S depth i h a b) ⊆ N S depth i h a b :=
  BDL26RXFiniteBlockTransport.lower_supported S depth i h _ _ a b (localized S depth i h a b)
end QEC.Coding.BDL26RXActiveErrorTransport
