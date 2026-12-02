-- Prove2me | solution 1 for Formalism.IndefR.Mult.goodPar_parB_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:09:56.351317+00:00
-- url     : https://prove2.me/submissions/41c2b7d1-a152-4079-941a-21b8312d6437

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Theorems.hex_e1.hex_49.Thm_Formalism_IndefR_Mult_good_parameter_second_base_space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta
open Formalism Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Mult
theorem _root_.solution (D : D7) : ∀ τ, GoodPar (D.sp.Y 0).rank ((D.sp.Y 0).sig (tauE D τ)).1
    ((D.sp.Y 0).sig (tauE D τ)).2 (parB (tparRec D) 0 τ) :=
  good_parameter_second_base_space D _ _
end Formalism.IndefR.Mult
