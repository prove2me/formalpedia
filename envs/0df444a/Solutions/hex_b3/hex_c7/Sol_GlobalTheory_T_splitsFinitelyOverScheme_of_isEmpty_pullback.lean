-- Prove2me | solution 1 for GlobalTheory.T.splitsFinitelyOverScheme_of_isEmpty_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:17.701718+00:00
-- url     : https://prove2.me/submissions/f8cda92e-8e08-4548-bff4-4f2686cf3aeb

import Mathlib
import Definitions.hex_27.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullback
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_6a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfIsEmptyPullbackStatement
import Theorems.hex_ca.hex_1b.Thm_GlobalTheory_EtC_Tr_splits_of_isEmpty_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Z X V : Scheme.{0}} (f : Z ⟶ X) (y : V ⟶ X), IsEmpty (pullback f y : Scheme.{0}) → GlobalTheory.EtC.Tr.Splits f y := by
  first | (exact @GlobalTheory.EtC.Tr.splits_of_isEmpty_pullback) | (exact GlobalTheory.EtC.Tr.splits_of_isEmpty_pullback) | (intros; apply GlobalTheory.EtC.Tr.splits_of_isEmpty_pullback  <;> assumption)
end _root_.GlobalTheory.T
