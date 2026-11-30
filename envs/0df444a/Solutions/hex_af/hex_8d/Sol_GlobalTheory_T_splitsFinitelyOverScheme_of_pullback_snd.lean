-- Prove2me | solution 1 for GlobalTheory.T.splitsFinitelyOverScheme_of_pullback_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:31:03.483201+00:00
-- url     : https://prove2.me/submissions/341a830d-cb35-4a46-86ad-db6e99d99d16

import Mathlib
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSnd
import Mathlib
import Definitions.hex_c6.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FibrePointsLEId
import Definitions.hex_73.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitsFinitelyOverSchemeOfPullbackSndStatement
import Theorems.hex_df.hex_53.Thm_GlobalTheory_EtC_Tr_splits_of_splits_pullback_snd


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
theorem _root_.solution : ∀ {Z X S V : Scheme.{0}} (f : Z ⟶ X) (x : S ⟶ X) (v : V ⟶ S), GlobalTheory.EtC.Tr.Splits (pullback.snd f x) v → GlobalTheory.EtC.Tr.Splits f (v ≫ x) := by
  first | (exact @GlobalTheory.EtC.Tr.splits_of_splits_pullback_snd) | (exact GlobalTheory.EtC.Tr.splits_of_splits_pullback_snd) | (intros; apply GlobalTheory.EtC.Tr.splits_of_splits_pullback_snd  <;> assumption)
end _root_.GlobalTheory.T
