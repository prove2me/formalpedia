-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.lstar_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:47:03.312812+00:00
-- url     : https://prove2.me/submissions/86eebbfe-9285-4f74-a330-37697858b3aa

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {R : Type} [CommRing R] {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (σ : R →+* R) (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i j : Fin (r + 1)) :
    lstar σ X i j = σ (X j i) := rfl
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
