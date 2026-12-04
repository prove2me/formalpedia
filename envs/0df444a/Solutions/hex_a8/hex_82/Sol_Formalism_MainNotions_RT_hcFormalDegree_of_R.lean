-- Prove2me | solution 1 for Formalism.MainNotions.RT.hcFormalDegree_of_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:22.075155+00:00
-- url     : https://prove2.me/submissions/7c922ac8-6c80-4203-90b0-80e3bb25f3e0

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Theorems.hex_6a.hex_be.Thm_Formalism_MainNotions_RT_cdScaleTie_iff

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
namespace Formalism.MainNotions.RT
theorem _root_.solution (h : HCFdegR) (D : D7) : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.HCFormalDegree D := fun hT => h D.cd D.s.cdScale ((cdScaleTie_iff D).mp hT)
end Formalism.MainNotions.RT
