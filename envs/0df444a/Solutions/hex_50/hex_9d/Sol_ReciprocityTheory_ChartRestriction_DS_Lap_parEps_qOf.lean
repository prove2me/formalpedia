-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.parEps_qOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:27.759103+00:00
-- url     : https://prove2.me/submissions/1ce9a54b-a30b-4e53-9862-0cfae9856a89

import Definitions.hex_52.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_GlueSt
import Definitions.hex_f1.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_Walk
import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_6b.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_ParEpsQOf
import Theorems.hex_00.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_noncompactCount_parabolicSign


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : qOf (parEps k r) = r + 1 :=
  noncompactCount_parabolicSign k r hk
end ReciprocityTheory.ChartRestriction.DS.Lap
