-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.lemma_E_mono_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:49.18869+00:00
-- url     : https://prove2.me/submissions/d1813451-5743-4451-87ad-a0b409d71c58

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.RadialRuleConsequences
theorem _root_.solution (D : Formalism.BasicNotions.D7) {Cg Cg' CI CI' : ℝ} (h1 : Cg ≤ Cg') (h2 : CI ≤ CI') (H : Conclusion1 D Cg CI) :
    Conclusion1 D Cg' CI' := by
  intro k0 hk L μsec I N f χ w hS hu hu' hg hN hI
  refine H k0 hk L μsec I N f χ w hS hu hu' ?_ hN ?_
  · intro a b hab
    refine le_trans ?_ (hg a b hab)
    gcongr
  · refine le_trans ?_ hI
    gcongr
end Formalism.MainNotions.RadialRuleConsequences
