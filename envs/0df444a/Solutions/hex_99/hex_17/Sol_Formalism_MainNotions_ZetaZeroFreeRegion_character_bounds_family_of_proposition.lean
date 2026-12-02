-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.character_bounds_family_of_proposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:18.014208+00:00
-- url     : https://prove2.me/submissions/4b7fe8d6-acb0-416d-96c7-d9c66676d8d2

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_d9.hex_de.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_restriction_dimension_of_division
import Theorems.hex_56.hex_c7.Thm_Formalism_MainNotions_flipTwoThree_restriction_dimension_of_division


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (Fm : DFamP) (ε0 : ℝ)
    (h5 : ∀ ε h0 h1, ShortIntervalPrimes.FamilyPrimesAsPropTwoFive (Fm ε h0 h1)) : ZetaZeroFreeRegion.FamilyCharacterSumBounds Fm ε0 := by
  intro ε h0 h1 _
  obtain ⟨C, hC, xa, hxa, ha⟩ := h5 ε h0 h1
  refine ⟨C, max xa ((Fm ε h0 h1).x1 + 1), hC, lt_of_lt_of_le hxa (le_max_left _ _), ?_⟩
  intro x hx i
  have hxa' : xa ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (Fm ε h0 h1).x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  apply ZetaZeroFreeRegion.restriction_dimension_of_division
  rw [(Fm ε h0 h1).L_x x i hx1, (Fm ε h0 h1).L_eps x i]
  exact ha x hxa' i
end _root_.Formalism.MainNotions.ZetaZeroFreeRegion
end Formalism.MainNotions.GlobalTheoryTheory
