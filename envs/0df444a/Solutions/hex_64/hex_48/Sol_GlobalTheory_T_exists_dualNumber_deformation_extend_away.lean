-- Prove2me | solution 1 for GlobalTheory.T.exists_dualNumber_deformation_extend_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:32:12.933031+00:00
-- url     : https://prove2.me/submissions/e1d88ef5-8213-4f7a-9230-c01bd609fd8d

import Mathlib
import Definitions.hex_ea.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAway
import Mathlib
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAwayStatement
import Theorems.hex_aa.hex_ca.Thm_GlobalTheory_dualNumber_deformation_extends_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] (g : S) [IsLocalization.Away g S'] (d : S →+* DualNumber S), (∀ s, (d s).fst = s) → ∃ d' : S' →+* DualNumber S', (∀ s, (d' s).fst = s) ∧ ∀ s, (d' (algebraMap S S' s)).snd = algebraMap S S' (d s).snd := by
  first | exact @GlobalTheory.dualNumber_deformation_extends_away | exact GlobalTheory.dualNumber_deformation_extends_away | (intros; apply GlobalTheory.dualNumber_deformation_extends_away <;> assumption)
end _root_.GlobalTheory.T
