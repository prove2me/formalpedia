-- Prove2me | solution 1 for PositivityTheory.ThKF.mkR_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:46:33.894303+00:00
-- url     : https://prove2.me/submissions/beb1ef46-2e1a-419c-bbce-d93c9ce92771

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] (β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ)
namespace PositivityTheory.ThKF
theorem _root_.solution {x : Q} : mkR β x = 0 ↔ β x = 0 := Submodule.Quotient.mk_eq_zero _
end PositivityTheory.ThKF
