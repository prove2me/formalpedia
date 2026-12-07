-- Prove2me | solution 1 for GlobalTheory.T.lowerTowerLifts_vanish_on_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:26:34.884931+00:00
-- url     : https://prove2.me/submissions/1b16b140-47d1-4db5-8e1f-3a9d7117b892

import Mathlib
import Definitions.hex_ab.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFock
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_3c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFockStatement
import Theorems.hex_2d.hex_6b.Thm_GlobalTheory_LowerMembersRule_lowFock


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : ProvA), Inputs D X → LowFock D X := by
  first | exact @GlobalTheory.LowerMembersRule.lowFock | exact GlobalTheory.LowerMembersRule.lowFock | (intros; apply GlobalTheory.LowerMembersRule.lowFock <;> assumption)
end _root_.GlobalTheory.T
