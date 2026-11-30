-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.tau_one_mem_orbit_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:32.337229+00:00
-- url     : https://prove2.me/submissions/71019375-b95e-4703-82ae-18298ec060ef

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33
theorem _root_.solution (φ : Formalism.HC.Frame) (t : φ.A) : φ.tau1 t ∈ φ.Psi := by
  show φ.chD (φ.tau1 t) = 1
  rfl
end Formalism.MainNotions.UnusedSlot33
