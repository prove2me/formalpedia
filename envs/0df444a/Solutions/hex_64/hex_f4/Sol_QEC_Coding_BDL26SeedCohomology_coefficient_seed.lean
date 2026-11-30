-- Prove2me | solution 1 for QEC.Coding.BDL26SeedCohomology.coefficient_seed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T04:56:49.635578+00:00
-- url     : https://prove2.me/submissions/ff7d286f-57d4-4431-b786-feced086beb1

import Definitions.hex_65.hex_f3.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDistance
import Definitions.hex_27.hex_73.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoder
import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26SeedCohomology
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26RZMap1CoordinateBridge BDL26LevelTwoDistance
namespace QEC.Coding.BDL26SeedCohomology
theorem _root_.solution : coefficient seedCocycle = 1 := by decide
end QEC.Coding.BDL26SeedCohomology
