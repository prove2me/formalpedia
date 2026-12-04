-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.Ec_eq_cornerM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:12:31.538608+00:00
-- url     : https://prove2.me/submissions/2727a85b-7f17-4dce-ab1b-964c87262203

import Mathlib
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Definitions.hex_ad.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentMatrixMapSecondComponent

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {K : Type*} [CommRing K] {r : ℕ}
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution : (Ec (K := K) r) = cornerM 1 := rfl
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
