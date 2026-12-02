-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.chebyshev_family_of_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:27:31.178101+00:00
-- url     : https://prove2.me/submissions/d32e7d32-a121-4f24-a681-109a231a9f79

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_b7.hex_da.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_fourth_hypothesis_of_lifting
import Theorems.hex_7d.hex_46.Thm_Formalism_MainNotions_flipTwoThree_fourth_hypothesis_of_lifting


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
    (h : ∀ ε h0 h1, ShortIntervalPrimes.Conclusion1Family (Fm ε h0 h1)) : ZetaZeroFreeRegion.FamilyLemmaTwoOne Fm ε0 := by
  intro ε h0 h1 _
  obtain ⟨C, hC, hp⟩ := h ε h0 h1
  refine ⟨C, 2, hC, one_lt_two, ?_⟩
  intro x hx i
  exact ZetaZeroFreeRegion.fourth_hypothesis_of_lifting _ _ _ (hp x (by linarith) i)
end _root_.Formalism.MainNotions.ZetaZeroFreeRegion
end Formalism.MainNotions.GlobalTheoryTheory
