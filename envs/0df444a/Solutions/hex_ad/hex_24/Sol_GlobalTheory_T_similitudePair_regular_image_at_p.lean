-- Prove2me | solution 1 for GlobalTheory.T.similitudePair_regular_image_at_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:11.961041+00:00
-- url     : https://prove2.me/submissions/10a42876-8a1a-4473-83f9-11dcfbf972e2

import Mathlib
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_2e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtPStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_LKMid_atP_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G), (∀ w, (P.atP.2 w).val.charpoly = P.pol.map (G.embW w)) ∧ regular₂ G P.atP ∧ ∀ y : P.cent, locC G y.1 ∈ Subgroup.centralizer {P.atP} := by
  first | (exact @GlobalTheory.LKMid.atP_regular) | (exact GlobalTheory.LKMid.atP_regular) | (intros; apply GlobalTheory.LKMid.atP_regular  <;> assumption)
end _root_.GlobalTheory.T
