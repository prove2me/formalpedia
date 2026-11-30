-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.card_HGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:11.139142+00:00
-- url     : https://prove2.me/submissions/a3ccc096-901c-43b8-8ff4-5dae1a849c0d

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Theorems.hex_79.hex_57.Thm_Formalism_FrobeniusOrbits_hostGroup
import Theorems.hex_1a.hex_3a.Thm_Formalism_HC_Frame_hostGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
theorem _root_.solution (e : ℕ) : Nat.card (HGrp e) = 2 ^ e :=
  (hostGroup e).2.2.2.2.2.2.1
end Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
