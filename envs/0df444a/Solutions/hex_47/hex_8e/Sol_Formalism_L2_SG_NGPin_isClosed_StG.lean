-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.isClosed_StG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:32:01.317584+00:00
-- url     : https://prove2.me/submissions/25fc9de5-ff62-45b6-a009-1f5466dbdb55

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Theorems.hex_12.hex_e1.Thm_Formalism_L2_SG_NGPin_coe_StG
import Theorems.hex_52.hex_d6.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_NinfG_closed
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NGPin
theorem _root_.solution (u u' : D.what₂.Word) (γ : X.B.I.Ginf) : IsClosed (StG X u u' γ : Set X.B.I.Ginf) := by
  rw [coe_StG]
  have h1 : IsClosed (X.NinfU u) := by rw [← ninf_eq X u]; exact ProductExactness.NinfG_closed X u
  have h2 : IsClosed (X.NinfU u') := by rw [← ninf_eq X u']; exact ProductExactness.NinfG_closed X u'
  have hc : Continuous (fun y : X.B.I.Ginf => γ⁻¹ * y * γ) := by fun_prop
  exact h1.inter (h2.preimage hc)
end Formalism.L2.SG.NGPin
