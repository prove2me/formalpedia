-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.torepK_toMK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:53.643418+00:00
-- url     : https://prove2.me/submissions/6d13f904-8966-4b5a-99d1-4cc9c1d4fb70

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (k : KG ε) : torepK ε k.2 = k := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
