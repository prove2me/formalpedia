-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.smInfUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:33:30.120047+00:00
-- url     : https://prove2.me/submissions/0a4f99dd-dd58-4bab-96d9-863aa1486d9f

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_1e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_SmInfUnitary
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : SmInfUnitaryStatement :=
  fun _ _ _ _ _ _ hσ => isInfUnitary_of_isDerivedOn hσ (isDerivedOn_smE hσ)
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
