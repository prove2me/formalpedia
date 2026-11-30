-- Prove2me | solution 1 for PI.StabPairsW.stabilizer_pair_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:00.020715+00:00
-- url     : https://prove2.me/submissions/7e828f3e-a902-4642-b6a6-ece83e54989d

import Definitions.hex_83.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_StabPairsOf
import Definitions.hex_75.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Forward
import Definitions.hex_6a.hex_7b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FrameInd
import Definitions.hex_4d.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Assembly
import Theorems.hex_15.hex_0c.Thm_PI_StabPairsW_gram_matrix_invariance
import Theorems.hex_65.hex_3a.Thm_PI_StabPairsW_pairFormula_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.StabPairsW
namespace PI.StabPairsW
theorem _root_.solution : PairFormula := pairFormula_of gram_matrix_invariance
end PI.StabPairsW
