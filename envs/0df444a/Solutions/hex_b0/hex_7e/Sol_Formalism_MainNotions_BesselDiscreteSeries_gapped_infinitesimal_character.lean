-- Prove2me | solution 1 for Formalism.MainNotions.BesselDiscreteSeries.gapped_infinitesimal_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:58:26.628513+00:00
-- url     : https://prove2.me/submissions/a671ac83-9085-4342-90a4-d84a75f23c95

import Definitions.hex_3c.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_InfCharDSGOf
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
import Definitions.hex_1e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AnyCap
import Definitions.hex_96.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopCap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_8d.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Compact
import Definitions.hex_02.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharG
import Theorems.hex_74.hex_d3.Thm_Formalism_MainNotions_BesselDiscreteSeries_infinitesimal_character_discrete_series_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace Formalism.MainNotions.BesselDiscreteSeries
theorem _root_.solution : Formalism.MainNotions.GapDS.InfCharDSG := infinitesimal_character_discrete_series_gap
end Formalism.MainNotions.BesselDiscreteSeries
