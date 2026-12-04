-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.TieHyp.fillsAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:29:31.858557+00:00
-- url     : https://prove2.me/submissions/346c6cc3-76ce-4cf0-b0b7-ff7ed2fa58a3

import Definitions.hex_83.hex_53.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmPoint
import Definitions.hex_77.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_GaugeExists
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
import Definitions.hex_41.hex_f2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmExtra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
namespace Formalism.MainNotions.Inhab
namespace TieHyp
theorem _root_.solution {D : D7} {gatT : GatTies D} {L0 : SizeData₂ D} {kapI : KapI} {ep : ℕ → ℕ}
    (H : TieHyp gatT L0 kapI ep) (K : G.Consts) (Cr : ℝ) (Λ : LatIn D) : FillsAll gatT (H.Gy K Cr Λ) :=
  fun _ _ _ _ _ j hj => (H.latHyp K Cr Λ).wZ_eq _ j hj
end TieHyp
end Formalism.MainNotions.Inhab
