-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.pieri_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:08.194771+00:00
-- url     : https://prove2.me/submissions/ab9f9e37-5f72-4436-9101-3841c10282fb

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_e3.hex_3e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightDominantHolds
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Definitions.hex_48.hex_11.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_GeneratedHighestWeightHolds
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Theorems.hex_8d.hex_b2.Thm_Formalism_CohomologicalDescent_LP_pieri_rule
import Theorems.hex_e3.hex_ad.Thm_Formalism_CohomologicalDescent_LP_generatedHighestWeight_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution : PieriGenerated := by
  intro K P M q _ _ _ _ _ _ _ _ EM B lam2 hF hgen n
  exact pieri_rule K P M q EM B lam2 hF (generatedHighestWeight_holds K M q EM B hF _ hgen) n
end Formalism.CohomologicalDescent.LP
