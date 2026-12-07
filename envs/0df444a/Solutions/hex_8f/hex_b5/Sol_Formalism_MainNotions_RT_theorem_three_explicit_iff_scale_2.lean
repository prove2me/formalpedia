-- Prove2me | solution 2 for Formalism.MainNotions.RT.theorem_three_explicit_iff_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:32:03.6463+00:00
-- url     : https://prove2.me/submissions/83f56df0-c0ea-4efc-8071-daf99f5e23f5

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S MeasureTheory Matrix
theorem solution (D : D7) : StandardLattice.DiscreteSeriesDegreeBoundsOfGap D ↔ DiscreteSeriesDegreeBoundsAtScale D.s.cdScale := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
