-- Prove2me | solution 1 for Formalism.L2.Th1.F.ThreeTermRelation.threeTermNum_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T04:28:51.520158+00:00
-- url     : https://prove2.me/submissions/4ae291ca-9642-407c-9a5b-8f02fc80edad

import Definitions.hex_0c.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaLine
import Definitions.hex_07.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_ThreeTermNumEqTwistedGammaOfSigmaZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.ThreeTermRelation
variable (L : PeriodPair) (b c : ℂ)
namespace Formalism.L2.Th1.F.ThreeTermRelation
theorem _root_.solution (he : SigmaEntire) (z : ℂ) (hzL : z ∉ L.lattice) :
    AnalyticAt ℂ (nAux L b c) z := by
  have h4 : AnalyticAt ℂ (wSigma L) z := (he L).analyticAt z
  have h5 := L.analyticOnNhd_weierstrassP z hzL
  have h6 := L.analyticOnNhd_derivWeierstrassP z hzL
  unfold nAux threeTermDet
  fun_prop
end Formalism.L2.Th1.F.ThreeTermRelation
