-- Prove2me | solution 1 for QEC.Coding.BDL26LevelTwoDistance.levelTwo_pureXMinimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T04:23:49.105043+00:00
-- url     : https://prove2.me/submissions/f303458b-281f-46fe-8ae9-f553f74abd69

import Definitions.hex_ae.hex_7a.Def_QEC_Coding_Core_Duality
import Definitions.hex_4f.hex_9e.Def_QEC_Coding_FiniteAlternatingConstruction_RXSeedSmallSupport
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
import Definitions.hex_2a.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoCode
import Definitions.hex_54.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_AlternatingCochain
import Definitions.hex_65.hex_f3.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDistance

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoDistance
open scoped BigOperators
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps BDL26LevelTwoCode
attribute [local instance] QEC.Coding.BDL26LevelTwoDistance.rzQDecidableEq
open BDL26DecodingGraph
namespace QEC.Coding.BDL26LevelTwoDistance
theorem _root_.solution (S : OddScale) :
    PureXLogicalMinimumDistance (levelTwoXCode S) (levelTwoZCode S)
      (levelTwoXDistance S) := Classical.choose_spec (levelTwo_exists_pureXMinimum S)
end QEC.Coding.BDL26LevelTwoDistance
