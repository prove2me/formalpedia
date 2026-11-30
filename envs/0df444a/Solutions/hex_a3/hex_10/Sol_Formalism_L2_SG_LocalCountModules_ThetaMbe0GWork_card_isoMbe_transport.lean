-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.card_isoMbe_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:18:44.384135+00:00
-- url     : https://prove2.me/submissions/31b25514-a7e7-4ece-a1f8-bb371cccdf39

import Definitions.hex_da.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_LiftMemHead
import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB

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
theorem _root_.solution {Z₁ Z₂ Z₁' Z₂' : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (e₁ : MbMod Z₁ ≃ₗ[R] MbMod Z₁') (e₂ : MbMod Z₂ ≃ₗ[R] MbMod Z₂') (s t v : R) (hs : IsUnit s) (hv : IsUnit v)
    (hb₁ : e₁ (s • bCls Z₁ + t • eCl Z₁) = bCls Z₁') (hb₂ : e₂ (s • bCls Z₂ + t • eCl Z₂) = bCls Z₂')
    (he₁ : e₁ (v • eCl Z₁) = eCl Z₁') (he₂ : e₂ (v • eCl Z₂) = eCl Z₂') :
    Nat.card (IsoMbe Z₁ Z₂) = Nat.card (IsoMbe Z₁' Z₂') :=
  Nat.card_congr (isoMbeTransport e₁ e₂ s t v hs hv hb₁ hb₂ he₁ he₂)
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
