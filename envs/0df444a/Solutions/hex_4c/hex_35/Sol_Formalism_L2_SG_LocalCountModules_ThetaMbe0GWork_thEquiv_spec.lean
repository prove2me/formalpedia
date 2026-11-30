-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.thEquiv_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:17:12.163387+00:00
-- url     : https://prove2.me/submissions/29146bac-7477-4e9c-9588-e1d0009481b1

import Definitions.hex_d2.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LaGLinApply
import Definitions.hex_dc.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientOfQuotientEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
variable (hs : M.split = some g) {Z₁ Z₂ : M.Mat (r + 1)} (TT : M.R)
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (γ : IsoMbe Z₁.Z Z₂.Z) {v w : Fin (r + 1) → M.R}
    (h : γ.1 (Submodule.Quotient.mk v) = Submodule.Quotient.mk w) :
    thEquiv hs TT γ (mk1 hs Z₁ TT v) = mk1 hs Z₂ TT w := thOf_spec hs TT γ.1.toLinearMap γ.2.1 γ.2.2 h
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
