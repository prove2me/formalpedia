-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LogSmallConstantBounds.eight_lt_lJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T00:08:45.434799+00:00
-- url     : https://prove2.me/submissions/c17a625e-33db-4259-8ded-dc3e597dc7d9

import Definitions.hex_97.hex_1c.Def_Formalism_PieriBlockIdeals_MertensReciprocalElementary
import Definitions.hex_d4.hex_49.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SharperSizeNeedsMleKFalse
import Definitions.hex_69.hex_7a.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LocalComponentGL
import Definitions.hex_e6.hex_5d.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LogarithmEquivalence
import Definitions.hex_23.hex_36.Def_Formalism_RankGapBounds_RankGapProofs_CardLargePrimeFactorsLeOneHolds
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Theorems.hex_01.hex_a4.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_seven_lt_lstar
import Theorems.hex_82.hex_e4.Thm_Formalism_CohomologicalDescent_LogSmallConstantBounds_lstar_add_one_lt_lJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LogSmallConstantBounds
open Classical
namespace Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem _root_.solution {P : Par} (H : P.Hyp) (G : P.Large) : 8 < P.lJ := by
  linarith [lstar_add_one_lt_lJ H G, seven_lt_lstar H G]
end Formalism.CohomologicalDescent.LogSmallConstantBounds
